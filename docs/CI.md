# Lean Verification CI (`lean-verification.yml`)

## 1. 目的と検証範囲

`TammesContactGraphs` の型検査・公理監査・ソース衛生検査を、エージェントや開発者ローカル環境の報告から独立した GitHub-hosted Ubuntu runner 上で機械的に再現・検証するための CI です。

- **ワークフロー定義**: `.github/workflows/lean-verification.yml`
- **共用検証スクリプト**: `scripts/verify_lean_ci.sh`, `scripts/check_lean_hygiene.py`, `scripts/run_measured.py`
- **実行トリガー**: `main` への `pull_request`、`main` への `push`、`workflow_dispatch`
- **権限・セキュリティ**: `permissions: { contents: read }` のみ。`pull_request_target`、self-hosted runner、外部シークレットは使用せず、すべての GitHub Actions を確認済みの 40 桁コミット SHA で固定しています。
- **検証範囲外（CI で実行しないもの）**: M2 列挙計算、数値反例スクリーニング（`scripts/screen_tammes17_counterexamples.py`）、および自動コミット。

## 2. 実行コマンド

CI とローカル環境の両方で、以下の共用コマンドを使用します（`LEAN_NUM_THREADS=2` 固定）。

```bash
# 1. 環境情報・固定依存ファイル（lean-toolchain / lakefile.toml / lake-manifest.json）の不変性確認
bash scripts/verify_lean_ci.sh env-info

# 2. リポジトリ自身の Lean ソース衛生検査（sorry / admit / 独自 axiom / native_decide / ローカル絶対パス）
bash scripts/verify_lean_ci.sh hygiene

# 3. 明示的ターゲットのクリーンビルド（M3/M4 ルート + M5 証明済みモジュール）
bash scripts/verify_lean_ci.sh build

# 4. Lean カーネルによる公理監査（M3/M4: 23項目、M5: 125項目、計148項目）
bash scripts/verify_lean_ci.sh axioms
```

`build` が対象とする明示的な `lake build` コマンド（`scripts/verify_lean_ci.sh` の `BUILD_TARGETS` で一元管理）：

```bash
lake build \
  TammesContactGraphs \
  TammesContactGraphs.GlobalOpt.Attainment \
  TammesContactGraphs.GlobalOpt.ContactGeom \
  TammesContactGraphs.GlobalOpt.Normalization \
  TammesContactGraphs.GlobalOpt.CombinatorialMap \
  TammesContactGraphs.GlobalOpt.ConvexHullTriangulation \
  TammesContactGraphs.GlobalOpt.SphericalFaces \
  TammesContactGraphs.GlobalOpt.ActiveMapConnectivity \
  TammesContactGraphs.GlobalOpt.SphericalPerimeter \
  TammesContactGraphs.GlobalOpt.RattlerFaces \
  TammesContactGraphs.GlobalOpt.Completeness
```

ローカル環境で `.lake/build` を保持したまま増分チェックしたい場合は `bash scripts/verify_lean_ci.sh build --keep-build` を使用できます（GitHub Actions では常に `.lake/build` を削除して毎回再ビルドします）。

## 3. キャッシュ方針

- **Mathlib 公式キャッシュを優先**: `leanprover/lean-action`（`auto-config: false`, `build: false`, `test: false`, `lint: false`, `use-github-cache: false`, `use-mathlib-cache: true`）により Lean `v4.35.0` をセットアップし、独自検証スクリプトと重複するビルド・テスト・リントを無効化したうえで公式 `lake exe cache get` のみを利用します。
- **GitHub Actions キャッシュの対象**: 外部パッケージ（`.lake/packages`）のみを `actions/cache` でキャッシュします。キーには `runner.os`、`runner.arch`、`lean-toolchain`、`lakefile.toml`、`lake-manifest.json` のハッシュを含め、`restore-keys` による曖昧なフォールバックは行いません。
- **自リポジトリ成果物はキャッシュしない**: `.lake/build` はキャッシュせず、ビルドステップ開始時に `rm -rf .lake/build` を実行して検証対象コミットから毎回再ビルドします。
- **依存関係の不変性・実体照合**: `lake update` は実行せず、依存準備直後に `git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json` で固定ファイルの無変更を確認するとともに、`.lake/packages` 配下の全外部パッケージの実際の Git HEAD が `lake-manifest.json` の `rev` と一致することを機械検証します。

## 4. 公理監査の方針

Lean 自身によるカーネル監査を正本とします。

```bash
lake env lean scripts/Axioms.lean    # M3/M4: 23項目
lake env lean scripts/AxiomsM5.lean  # M5: 125項目
```

- 許可する公理は **`propext`、`Classical.choice`、`Quot.sound`** のみです。
- `scripts/verify_lean_ci.sh axioms` は Lean 実行前に軽量な整合性検査を行い、`scripts/Axioms.lean`（23項目以上）と `scripts/AxiomsM5.lean`（125項目以上）の存在、`#guard_msgs` と `#print axioms` 件数の一致、および期待公理に標準 3 公理以外が含まれていないことを検証することで、監査スクリプトの削除や緩和を検出します。
- 既存の `#guard_msgs` と `#print axioms` をそのまま実行し、不一致や `sorryAx`・`Lean.ofReduceBool`（`native_decide`）の混入があれば CI 全体を失敗させます。
- `scripts/check_lean_hygiene.py` はコメント（`--` およびネストされた `/- ... -/`）と文字列リテラルを除外したうえで `sorry` / `admit` / `axiom` 宣言 / `native_decide`、および生テキスト内のローカル絶対パスを検出する補助検査です。
- 監査項目の削除や緩和によって CI を通過させることは禁止します。

## 5. リソース計測の方法

- ジョブのタイムアウトは `timeout-minutes: 90`、Lean の並列度は `LEAN_NUM_THREADS=2` です。
- `scripts/run_measured.py` が各ステップ（`hygiene`、`lake-build`、`axioms-m3m4`、`axioms-m5`）の経過時間（wall）、CPU 時間（user + sys）、最大 RSS（`resource.getrusage(RUSAGE_CHILDREN)`）を計測し、依存準備（`deps-setup`）の経過時間と合わせて `$RUNNER_TEMP/lean-verification-logs/metrics.jsonl` に記録します。`deps-setup` の CPU 時間と最大 RSS は未計測（`N/A (unmeasured)`）として明示し、合計行でもゼロ扱いせず計測済みステップのみの値であることを注記します。
- ステップ成否にかかわらず（`if: always()`）、Markdown サマリーを GitHub Actions の Job Summary（`$GITHUB_STEP_SUMMARY`）へ出力し、全ログと計測ファイルを Artifact（`lean-verification-logs-<run_id>-<attempt>`, 30日保持）として保存します。
- GitHub Actions の計算資源はローカル Stage 0 予算（Linux / macOS の正規化台帳 `results/stage0_cpu_ledger.json`、`docs/COMPUTE_ACCOUNTING.md` 参照）とは別の `github_actions_ci` カテゴリとして完全に分離して管理し、CI からの自動コミットは行いません。

## 6. 既知の外部依存警告

`lake build` 中に外部依存 `.lake/packages/lean-geometric-rigidity/.../Goal.lean` を再生する際、`declaration uses sorry` の警告が出力されることがあります。

- この警告は外部パッケージ由来であり、`TammesContactGraphs` の M3/M4・M5 定理は `Goal.lean` に依存していません。
- CI ではすべての警告を無条件に抑制することは行わず、`scripts/check_lean_hygiene.py`（自リポジトリのみ対象）と `scripts/Axioms.lean` / `scripts/AxiomsM5.lean`（対象 148 定理のカーネル公理依存監査）によって外部警告と対象定理の健全性を明確に区別します。

## 7. CI 失敗時の対応

1. GitHub Actions の Job Summary とアップロードされた Artifact（`env_info.log`, `hygiene.log`, `build.log`, `axioms_m3m4.log`, `axioms_m5.log`, `metrics.jsonl`）を確認し、失敗したステップを特定します。
2. **`env-info` 失敗**: `lean-toolchain` / `lakefile.toml` / `lake-manifest.json` に意図しない差分がないか確認します。
3. **`hygiene` 失敗**: 指摘されたファイル・行の `sorry`、`admit`、独自 `axiom`、`native_decide`、またはローカル絶対パスを除去します。
4. **`build` / `axioms` 失敗**: ローカルで `bash scripts/verify_lean_ci.sh build` および `bash scripts/verify_lean_ci.sh axioms` を再現実行し、証明コードまたは公理依存を修正します（監査項目の削除や `continue-on-error` 追加は不可）。

## 8. 新しい Lean モジュールを追加するときの手順

将来 `TammesContactGraphs/GlobalOpt/SphericalFaces.lean` や `TammesContactGraphs/GlobalOpt/Completeness.lean` などの新モジュールを追加して検証対象に含める場合は、同一 PR 内で以下をセットで更新します。

1. `scripts/verify_lean_ci.sh` の `BUILD_TARGETS` 配列に新モジュール名（例: `TammesContactGraphs.GlobalOpt.SphericalFaces`）を追加する。
2. `scripts/AxiomsM5.lean` に新モジュールの `import` と主要定理の `#guard_msgs` + `#print axioms` を追加する。
3. `INDEX.md` のモジュール一覧・監査項目数を更新する。

## 9. CI の責務分離とブランチ保護の必須ステータスチェック

計算資源台帳やドキュメントのみを変更する PR で Lean / Mathlib の全体再ビルドが走らないよう、CI を 2 つのワークフローに分離しています。

1. **`Lean Verification`**（`.github/workflows/lean-verification.yml`、Ubuntu）:
   - `main` のブランチ保護で必須ステータスチェックに設定するジョブ名です。
   - ワークフロー先頭に `paths:` フィルタを置くと、非 Lean 変更のみの PR で必須チェックが永久に `Expected` 待機となるため、ジョブ内で `git diff --name-only` による変更範囲判定（`Detect Lean verification scope`）を行います。
   - **フル検証を実行する対象**: `*.lean`（`TammesContactGraphs/**`、`scripts/Axioms.lean`、`scripts/AxiomsM5.lean` を含む）、`lean-toolchain`、`lakefile.toml`、`lakefile.lean`、`lake-manifest.json`、`scripts/check_lean_hygiene.py`、`scripts/verify_lean_ci.sh`、`.github/workflows/lean-verification.yml` の変更、および手動実行（`workflow_dispatch`）。
   - 台帳 JSON・台帳管理 Python・台帳テスト・ドキュメントのみの変更時は、Lean / Mathlib のセットアップと再ビルドをスキップして数秒で `success` を返します。
2. **`Compute Accounting`**（`.github/workflows/compute-accounting.yml`、`ubuntu-latest` / `macos-latest` マトリックス）:
   - Lean、Mathlib、`plantri`、SymPy を一切インストールせず、標準ライブラリの `python3` のみで `tests/test_stage0_accounting.py`、台帳スキーマ検証、`preflight` 判定、および `scripts/run_measured.py` の既存 CI 後方互換性（`metrics.jsonl`、`--record-wall`、`--render-summary`、終了コード保持、非台帳モード）を検証します。
