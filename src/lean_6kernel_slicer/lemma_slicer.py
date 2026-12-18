"""Stateless Lemma-Boundary Witness Slicer & Lean 4.36.0 Code Generator."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, List, Optional, Sequence

from .zhex_codec import encode_zhex_list


@dataclass(frozen=True)
class SliceSegment:
    index: int
    start_state: int
    end_state: int
    witnesses: List[int]
    zhex_payload: str


def slice_witness_transitions(
    step_fn: Callable[[int, int], Optional[int]],
    initial_state: int,
    witnesses: Sequence[int],
    max_steps_per_slice: int = 220,
) -> List[SliceSegment]:
    """Partition `witnesses` into stateless checkpoint segments of at most `max_steps_per_slice` steps."""
    if max_steps_per_slice <= 0:
        raise ValueError("max_steps_per_slice must be >= 1")
    if len(witnesses) == 0:
        return [
            SliceSegment(
                index=0,
                start_state=initial_state,
                end_state=initial_state,
                witnesses=[],
                zhex_payload="!",
            )
        ]

    segments: List[SliceSegment] = []
    cur_state = initial_state
    for idx, offset in enumerate(range(0, len(witnesses), max_steps_per_slice)):
        chunk = list(witnesses[offset : offset + max_steps_per_slice])
        seg_start = cur_state
        for w in chunk:
            nxt = step_fn(w, cur_state)
            if nxt is None:
                raise ValueError(f"step_fn returned None at witness {w} from state {cur_state}")
            cur_state = nxt
        segments.append(
            SliceSegment(
                index=idx,
                start_state=seg_start,
                end_state=cur_state,
                witnesses=chunk,
                zhex_payload=encode_zhex_list(chunk),
            )
        )
    return segments


def emit_stateless_lean_module(
    namespace: str,
    theorem_name: str,
    step_ident: str,
    segments: Sequence[SliceSegment],
) -> str:
    """Emit a self-contained Lean 4.36.0 module chaining `kernel_exists_nat_slice` checkpoints."""
    if not segments:
        raise ValueError("segments must be non-empty")

    lines: List[str] = [
        "import Lean6KernelSlicer.ZHex",
        "import Lean6KernelSlicer.StatelessSlice",
        "",
        f"namespace {namespace}",
        "",
        "open Lean6KernelSlicer.ZHex",
        "open Lean6KernelSlicer.StatelessSlice",
        "",
        f"def {theorem_name}_st0 : Nat := {segments[0].start_state}",
    ]
    for seg in segments:
        lines.append(f"def {theorem_name}_st{seg.index + 1} : Nat := {seg.end_state}")
    lines.append("")

    for seg in segments:
        st_a = f"{theorem_name}_st{seg.index}"
        st_b = f"{theorem_name}_st{seg.index + 1}"
        lines.extend(
            [
                f"kernel_exists_nat_slice {theorem_name}_seg_{seg.index} @ Nat :",
                f"    {step_ident} | {st_a} => {st_b} :=",
                f'  (zhex_list "{seg.zhex_payload}")',
                "",
            ]
        )

    chain_expr = f"{theorem_name}_seg_{len(segments) - 1}"
    for i in range(len(segments) - 2, -1, -1):
        chain_expr = f"(sliceTransitionVerified_trans {theorem_name}_seg_{i} {chain_expr})"

    final_st = f"{theorem_name}_st{len(segments)}"
    lines.extend(
        [
            f"theorem {theorem_name} : SliceTransitionVerified {step_ident} {theorem_name}_st0 {final_st} :=",
            f"  {chain_expr}",
            "",
            f"end {namespace}",
            f"#print axioms {namespace}.{theorem_name}",
            "",
        ]
    )
    return "\n".join(lines)
