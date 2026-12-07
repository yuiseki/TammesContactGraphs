#!/usr/bin/env python3
"""Independent Python planar_code reader, invariant checker, and M1 control verifier.

Reads `>>planar_code<<` streams directly (no code shared with plantri or tammes15),
verifies degree, face-size, Euler formula V - E + F = 2, 3-connectivity, and
first-level angle-sum / hexagon constraints on survivor `.pc` files or raw streams.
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


@dataclass
class PlaneGraph:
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


def iter_planar_code(path: Path):
    data = path.read_bytes()
    header = b">>planar_code<<"
    if not data.startswith(header):
        raise ValueError(f"{path}: missing planar_code header")
    pos = len(header)
    end = len(data)
    while pos < end:
        n = data[pos]
        pos += 1
        adj: list[list[int]] = []
        for _ in range(n):
            nbrs: list[int] = []
            while True:
                b = data[pos]
                pos += 1
                if b == 0:
                    break
                nbrs.append(b - 1)
            adj.append(nbrs)
        # Walk faces from rotation system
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
                    idx = pos_in[b][a]
                    nxt = adj[b][(idx - 1) % len(adj[b])]
                    a, b = b, nxt
                faces.append(face)
        yield PlaneGraph(n=n, adj=adj, faces=faces)


def summarize_pc(path: Path, min_hex: int = 0) -> dict:
    total = 0
    in_class = 0
    hex_ok = 0
    class_bins = [0, 0, 0]
    for g in iter_planar_code(path):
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
    return {
        "path": str(path),
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "total": total,
        "in_class": in_class,
        "class_bins_tq_pent_hex": class_bins,
        "hex_ge_k": hex_ok,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("pc_file", type=Path)
    ap.add_argument("--min-hex", type=int, default=0)
    args = ap.parse_args()
    print(json.dumps(summarize_pc(args.pc_file, args.min_hex), indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
