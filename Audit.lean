import Lean6KernelSlicer.ZHex
import Lean6KernelSlicer.StatelessSlice

/-!
# Compile-Time Verification of `ZHex` Round-Trip, Malformed Input Rejection, Statement Equality & Zero Axioms
-/

namespace Lean6KernelSlicer.Audit

open Lean6KernelSlicer.ZHex
open Lean6KernelSlicer.StatelessSlice

/-- Benchmark state machine verifying sparse 64-bit witness transitions in Lean's pure kernel. -/
def hashStep (w : Nat) (acc : Nat) : Option Nat :=
  if w == 0 then none
  else some (((acc * 1315423911) + w) % 4294967291)

-- 1. Runtime & elaboration ZHex round-trip checks (`0` `native_decide`):
theorem zhex_roundtrip_single :
    zrn "41d255I241984I282" = 0x41d2550024198400282 := rfl

theorem zhex_roundtrip_runtime :
    decodeZHexStringChecked "41d255I241984I282" = .ok 0x41d2550024198400282 := rfl

theorem zhex_roundtrip_blocks :
    zhex_blocks "2;!;1I3,4J5" = [[2], [], [0x1003, 0x40005]] := rfl

-- 2. Malformed ZHex rejection checks (`isOk = false` by pure kernel reduction `rfl`):
theorem zhex_rejects_empty_token :
    (decodeZHexStringChecked "").isOk = false := rfl

theorem zhex_rejects_short_zero_run :
    (decodeZHexStringChecked "1H2").isOk = false := rfl

theorem zhex_rejects_leading_zero_run_digit :
    (decodeZHexStringChecked "1GI2").isOk = false := rfl

theorem zhex_rejects_bad_char :
    (decodeZHexStringChecked "1Z2").isOk = false := rfl

theorem zhex_rejects_trailing_comma :
    (decodeZHexListChecked "1,2,").isOk = false := rfl

-- 3. Monolithic vs. 3-Slice Stateless Replay on Identical 6-Step Witness
-- `[0x10001, 0x200003, 0x4005, 0x600007, 0x8009, 0xa0000b]` (`'J'=3`, `'K'=4`, `'I'=2`):
def st0 : Nat := 7
def st1 : Nat := 3915689626
def st2 : Nat := 2447339931
def st3 : Nat := 3952098298

kernel_exists_nat_slice monolithic_transition @ Nat :
    hashStep | st0 => st3 :=
  (zhex_list "1J1,2K3,4I5,6K7,8I9,aKb")

kernel_exists_nat_slice slice_01 @ Nat :
    hashStep | st0 => st1 :=
  (zhex_list "1J1,2K3")

kernel_exists_nat_slice slice_12 @ Nat :
    hashStep | st1 => st2 :=
  (zhex_list "4I5,6K7")

kernel_exists_nat_slice slice_23 @ Nat :
    hashStep | st2 => st3 :=
  (zhex_list "8I9,aKb")

theorem sliced_transition : SliceTransitionVerified hashStep st0 st3 :=
  sliceTransitionVerified_trans slice_01
    (sliceTransitionVerified_trans slice_12 slice_23)

/-- Exported theorem-type equality (`DefEq`) between monolithic and sliced proofs. -/
def exportedStatementType : Prop := SliceTransitionVerified hashStep st0 st3

theorem monolithic_has_exact_exported_type : exportedStatementType :=
  monolithic_transition

theorem sliced_has_exact_exported_type : exportedStatementType :=
  sliced_transition

theorem monolithic_and_sliced_proof_irrelevance :
    monolithic_transition = sliced_transition := rfl

end Lean6KernelSlicer.Audit

#print axioms Lean6KernelSlicer.Audit.zhex_roundtrip_single
#print axioms Lean6KernelSlicer.Audit.zhex_roundtrip_runtime
#print axioms Lean6KernelSlicer.Audit.zhex_rejects_short_zero_run
#print axioms Lean6KernelSlicer.Audit.zhex_rejects_leading_zero_run_digit
#print axioms Lean6KernelSlicer.Audit.zhex_rejects_trailing_comma
#print axioms Lean6KernelSlicer.Audit.monolithic_transition
#print axioms Lean6KernelSlicer.Audit.sliced_transition
#print axioms Lean6KernelSlicer.Audit.monolithic_and_sliced_proof_irrelevance
