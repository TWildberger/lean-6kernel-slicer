# `lean-6kernel-slicer`: Zero-Axiom `ZHex` Certificate Compaction & Stateless Lemma-Boundary Slicing (`Lean 4.36.0`)

Standalone, zero-Mathlib-dependency **Lean `v4.36.0` + Python** toolkit extracted and generalized from `jsp-000093-erdos76` for multi-kernel proof replay (`Lean default`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron`) on `16 GB` commodity hardware.

## Supported Operations

1. **Zero-Run-Compressed Hex (`ZHex`) Packer & Pure-Kernel Decoder (`src/lean_6kernel_slicer/zhex_codec.py`, `Lean6KernelSlicer/ZHex.lean`):**
   - Compresses sparse arbitrary-precision `Nat`, `List Nat`, and `List (List Nat)` certificates using `'G'..'V'` base-16 zero-nibble run lengths (`z ≥ 2`).
   - Enforces canonicality and malformed-input rejection (`rfl`-reducible `decodeZHexStringChecked` in Lean 4 + `ZHexDecodeError` in Python).
2. **Stateless Lemma-Boundary Witness Slicer (`src/lean_6kernel_slicer/lemma_slicer.py`, `Lean6KernelSlicer/StatelessSlice.lean`):**
   - Splits high-step pure-kernel transitions across explicit state checkpoints (`kernel_exists_nat_slice`) under `withExporting true`, keeping raw witness lists inside `.olean.private` with **`#print axioms` = `[]`** (`0` axioms, `0` `sorry`, `0` `native_decide`) and exporting the **exact same theorem statement** (`SliceTransitionVerified step st0 stFinal`) as an unsliced monolithic proof (`Audit.lean`).
3. **Declaration & Witness-Weight DAG Profiler (`src/lean_6kernel_slicer/dag_profiler.py`):**
   - Reports declaration counts, out-degree distribution, DAG depth, and the $\sum u_w^2$ quadratic WHNF cache-pressure **blowup-risk heuristic** across real `jsp-000093-erdos76` shards and synthetic stress DAGs, paired with pinned external checker revision metadata (including `con-ron` `39de395` vs. `88739d4`, Nov 30, 2026).

## Verification

```bash
lake build
PYTHONPATH=src pytest -v tests
python3 scripts/run_slicer_benchmark.py
```
