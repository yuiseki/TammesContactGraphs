#!/usr/bin/env python3
"""Independent Python planar_code streaming invariant filter and M1 control checker.

Important scope distinction:
- This module is an *independent class and invariant filter* applied to existing
  `>>planar_code<<` streams emitted by `plantri` or `tfilter`.
- It is NOT an independent graph generator and does NOT verify enumeration
  completeness of `plantri` itself.

Implementation note:
- Reads and SHA-256 hashes input files in a single streaming pass (64 KiB chunks)
  without loading entire `.pc` files into memory.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from collections import deque
from dataclasses import dataclass
from pathlib import Path

PLANAR_CODE_HEADER = b">>planar_code<<"


@dataclass
class PlaneGraph:
    """Single planar embedding parsed from planar_code."""

    n: int
    adj: list[list[int]]
    faces: list[list[int]]

    @property
    def degrees(self) -> list[int]:
        return [len(nbrs) for nbrs in self.adj]

    @property
    def num_edges(self) -> int:
        s = sum(len(nbrs) for nbrs in self.adj)
        assert s % 2 == 0
        return s // 2

    def is_3_connected(self) -> bool:
        """Verify vertex 3-connectivity by checking G \\ {u, v} connectivity for all pairs."""
        if self.n < 4:
            return False
        for u, v in itertools.combinations(range(self.n), 2):
            blocked = {u, v}
            start = next(w for w in range(self.n) if w not in blocked)
            vis = {start}
            q = deque([start])
            while q:
                x = q.popleft()
                for y in self.adj[x]:
                    if y not in blocked and y not in vis:
                        vis.add(y)
                        q.append(y)
            if len(vis) != self.n - 2:
                return False
        return True

    def in_class(self, max_deg: int = 5, max_face: int = 6) -> tuple[bool, int]:
        """Verify degree bounds, face-length bounds, Euler formula, and 3-connectivity."""
        degs = self.degrees
        if any(d < 3 or d > max_deg for d in degs):
            return False, 0
        if not self.faces:
            return False, 0
        sizes = [len(f) for f in self.faces]
        if any(s < 3 or s > max_face for s in sizes):
            return False, 0
        if self.n - self.num_edges + len(self.faces) != 2:
            return False, 0
        if not self.is_3_connected():
            return False, 0
        return True, max(sizes)


class _HashingByteStream:
    """Single-pass buffered byte reader that incrementally computes SHA-256."""

    def __init__(self, path: Path, chunk_size: int = 65536) -> None:
        self.path = path
        self.chunk_size = chunk_size
        self._fp = None
        self._hasher = hashlib.sha256()
        self._buf = bytearray()
        self._pos = 0
        self.bytes_read = 0

    def __enter__(self) -> "_HashingByteStream":
        self._fp = self.path.open("rb", buffering=1024 * 1024)
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        if self._fp is not None:
            self._fp.close()
            self._fp = None

    def _fill(self) -> bool:
        assert self._fp is not None
        chunk = self._fp.read(self.chunk_size)
        if not chunk:
            return False
        self._hasher.update(chunk)
        self.bytes_read += len(chunk)
        self._buf = bytearray(chunk)
        self._pos = 0
        return True

    def read_byte(self) -> int | None:
        """Return next byte as int (0..255), or None at clean EOF."""
        if self._pos >= len(self._buf):
            if not self._fill():
                return None
        b = self._buf[self._pos]
        self._pos += 1
        return b

    def read_exact(self, count: int) -> bytes:
        """Read exactly `count` bytes or raise ValueError on short read."""
        out = bytearray()
        while len(out) < count:
            if self._pos >= len(self._buf):
                if not self._fill():
                    raise ValueError(
                        f"{self.path}: unexpected EOF (wanted {count} bytes, got {len(out)})"
                    )
            take = min(count - len(out), len(self._buf) - self._pos)
            out.extend(self._buf[self._pos : self._pos + take])
            self._pos += take
        return bytes(out)

    def hexdigest(self) -> str:
        return self._hasher.hexdigest()


def _walk_faces(n: int, adj: list[list[int]]) -> list[list[int]]:
    """Recover facial walks directly from the planar rotation system."""
    pos_in = [{} for _ in range(n)]
    for u in range(n):
        for idx, v in enumerate(adj[u]):
            pos_in[u][v] = idx
    used: set[tuple[int, int]] = set()
    faces: list[list[int]] = []
    for u in range(n):
        for v in adj[u]:
            if (u, v) in used:
                continue
            face: list[int] = []
            a, b = u, v
            while (a, b) not in used:
                used.add((a, b))
                face.append(a)
                idx = pos_in[b].get(a)
                if idx is None:
                    raise ValueError(f"asymmetric directed edge ({a}, {b}) in planar_code")
                nxt = adj[b][(idx - 1) % len(adj[b])]
                a, b = b, nxt
            faces.append(face)
    return faces


def _iter_planar_code_stream(stream: _HashingByteStream):
    """Yield `PlaneGraph` records sequentially from an opened `_HashingByteStream`."""
    try:
        hdr = stream.read_exact(len(PLANAR_CODE_HEADER))
    except ValueError as exc:
        raise ValueError(f"{stream.path}: missing planar_code header") from exc
    if hdr != PLANAR_CODE_HEADER:
        raise ValueError(f"{stream.path}: missing planar_code header")

    while True:
        n = stream.read_byte()
        if n is None:
            break
        if n <= 0:
            raise ValueError(f"{stream.path}: invalid vertex count {n}")
        adj: list[list[int]] = []
        for u in range(n):
            nbrs: list[int] = []
            while True:
                b = stream.read_byte()
                if b is None:
                    raise ValueError(f"{stream.path}: truncated record at vertex {u}/{n}")
                if b == 0:
                    break
                if b > n:
                    raise ValueError(
                        f"{stream.path}: neighbor index {b} out of range for n={n}"
                    )
                nbrs.append(b - 1)
            adj.append(nbrs)
        faces = _walk_faces(n, adj)
        yield PlaneGraph(n=n, adj=adj, faces=faces)


def iter_planar_code(path: Path, chunk_size: int = 65536):
    """Stream `PlaneGraph` records from `path` without loading the file into memory."""
    with _HashingByteStream(path, chunk_size=chunk_size) as stream:
        yield from _iter_planar_code_stream(stream)


def summarize_pc(path: Path, min_hex: int = 0, chunk_size: int = 65536) -> dict:
    """Validate and SHA-256 hash a planar_code file in a single streaming pass."""
    total = 0
    in_class = 0
    hex_ok = 0
    class_bins = [0, 0, 0]
    with _HashingByteStream(path, chunk_size=chunk_size) as stream:
        for g in _iter_planar_code_stream(stream):
            total += 1
            ok, maxf = g.in_class()
            if ok:
                in_class += 1
                if maxf <= 4:
                    class_bins[0] += 1
                elif maxf == 5:
                    class_bins[1] += 1
                else:
                    class_bins[2] += 1
            nhex = sum(1 for f in g.faces if len(f) == 6)
            if nhex >= min_hex:
                hex_ok += 1
        digest = stream.hexdigest()
        bytes_read = stream.bytes_read
    return {
        "path": str(path),
        "sha256": digest,
        "bytes_read": bytes_read,
        "total": total,
        "in_class": in_class,
        "class_bins_tq_pent_hex": class_bins,
        "hex_ge_k": hex_ok,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("pc_file", type=Path)
    ap.add_argument("--min-hex", type=int, default=0)
    ap.add_argument("--chunk-size", type=int, default=65536)
    args = ap.parse_args()
    print(json.dumps(summarize_pc(args.pc_file, args.min_hex, args.chunk_size), indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
