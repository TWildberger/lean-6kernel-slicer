"""Declaration & Term-Sharing DAG Profiler for Multi-Kernel Lean 4 Replay.

Computes structural metrics on proof/certificate declaration DAGs:
- Declaration count, out-degree distribution, and longest dependency chain depth.
- Per-declaration witness work `u_w` and the quadratic WHNF cache-pressure **blowup-risk heuristic**
  `sum(u_w^2)` (explicitly reported as an empirical risk score rather than a universal runtime model,
  alongside pinned 6-kernel checker revision metadata).
"""

from __future__ import annotations

import re
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, List, Mapping, Sequence


PINNED_CHECKER_REVISIONS: Dict[str, Dict[str, str]] = {
    "lean_default_kernel": {
        "implementation": "Lean 4 C++ kernel",
        "pinned_toolchain": "leanprover/lean4:v4.36.0",
        "notes": "Reference C++ kernel (`lean --stdin` / `lake build`).",
    },
    "leanchecker_fresh": {
        "implementation": "leanchecker --fresh",
        "pinned_toolchain": "leanprover/lean4:v4.36.0",
        "notes": "Fresh environment replay from `.olean` files.",
    },
    "leanchecker_paranoid": {
        "implementation": "lake comparator --paranoid (leanchecker)",
        "pinned_toolchain": "palomar-standard-v1 / lean4:v4.36.0",
        "notes": "Isolated bubblewrap specification-boundary comparator.",
    },
    "lean4lean": {
        "implementation": "digama0/lean4lean (Lean-in-Lean typechecker)",
        "pinned_toolchain": "Lean Kernel Arena / v4.36.0 bundle",
        "notes": "Self-hosted Lean 4 kernel translation.",
    },
    "nanoda_bin": {
        "implementation": "ammkrn/nanoda_lib (Rust kernel)",
        "pinned_toolchain": "Lean Kernel Arena / v4.36.0 bundle",
        "notes": "Independent multi-threaded Rust typechecker.",
    },
    "con_leche": {
        "implementation": "con-leche independent kernel",
        "pinned_toolchain": "Lean Kernel Arena / v4.36.0 bundle",
        "notes": "Strict independent export-format checker.",
    },
    "con_ron": {
        "implementation": "con-ron hash-consed Rust checker",
        "arena_sep_2026_rev": "39de395",
        "arena_nov_2026_rev": "88739d4",
        "notes": (
            "Hash-consed Rust term table; re-pin exact checker revision (`39de395` vs. "
            "`88739d4`, 2026-11-30) whenever calibrating WHNF cache-pressure heuristics."
        ),
    },
}


@dataclass(frozen=True)
class DAGProfileReport:
    num_declarations: int
    num_edges: int
    max_out_degree: int
    mean_out_degree: float
    max_in_degree: int
    dag_depth: int
    total_uw: int
    max_uw: int
    sum_uw_sq_risk_heuristic: int
    num_outliers_above_cap: int
    cap_uw: int

    def to_dict(self) -> Dict[str, object]:
        return asdict(self)


def profile_declaration_dag(
    edges: Mapping[str, Sequence[str]],
    uw_weights: Mapping[str, int],
    cap_uw: int = 220,
) -> DAGProfileReport:
    """Profile a declaration dependency DAG (`node -> list of dependencies`) and witness weights `u_w`."""
    nodes = sorted(set(edges.keys()) | set(uw_weights.keys()) | {d for deps in edges.values() for d in deps})
    if not nodes:
        return DAGProfileReport(0, 0, 0, 0.0, 0, 0, 0, 0, 0, 0, cap_uw)

    in_deg: Dict[str, int] = {n: 0 for n in nodes}
    out_deg: Dict[str, int] = {n: 0 for n in nodes}
    num_edges = 0
    for u in nodes:
        deps = list(dict.fromkeys(edges.get(u, ())))
        out_deg[u] = len(deps)
        num_edges += len(deps)
        for v in deps:
            in_deg[v] = in_deg.get(v, 0) + 1

    memo_depth: Dict[str, int] = {}
    visiting: set[str] = set()

    def depth(u: str) -> int:
        if u in memo_depth:
            return memo_depth[u]
        if u in visiting:
            raise ValueError(f"cycle detected in declaration graph at {u!r}")
        visiting.add(u)
        deps = edges.get(u, ())
        d = 1 + max((depth(v) for v in deps), default=0)
        visiting.remove(u)
        memo_depth[u] = d
        return d

    max_depth = max(depth(n) for n in nodes)
    uws = [max(0, int(uw_weights.get(n, 0))) for n in nodes]
    sum_uw_sq = sum(w * w for w in uws)
    outliers = sum(1 for w in uws if w > cap_uw)

    return DAGProfileReport(
        num_declarations=len(nodes),
        num_edges=num_edges,
        max_out_degree=max(out_deg.values()),
        mean_out_degree=round(num_edges / len(nodes), 4),
        max_in_degree=max(in_deg.values()),
        dag_depth=max_depth,
        total_uw=sum(uws),
        max_uw=max(uws),
        sum_uw_sq_risk_heuristic=sum_uw_sq,
        num_outliers_above_cap=outliers,
        cap_uw=cap_uw,
    )


def simulate_cap_slicing_on_weights(uw_weights: Mapping[str, int], cap_uw: int = 220) -> Dict[str, int]:
    """Split each declaration with `u_w > cap_uw` into `ceil(u_w / cap_uw)` stateless slice lemmas."""
    sliced: Dict[str, int] = {}
    for name, w in uw_weights.items():
        if w <= cap_uw:
            sliced[name] = w
        else:
            rem = w
            idx = 0
            while rem > 0:
                chunk = min(cap_uw, rem)
                sliced[f"{name}__slice_{idx}"] = chunk
                rem -= chunk
                idx += 1
    return sliced


def make_deep_chain_dag(length: int = 64, uw_per_node: int = 25) -> tuple[Dict[str, List[str]], Dict[str, int]]:
    edges = {f"d_{i}": ([f"d_{i - 1}"] if i > 0 else []) for i in range(length)}
    weights = {f"d_{i}": uw_per_node for i in range(length)}
    return edges, weights


def make_high_fanout_dag(num_leaves: int = 128, uw_leaf: int = 15) -> tuple[Dict[str, List[str]], Dict[str, int]]:
    edges: Dict[str, List[str]] = {f"leaf_{i}": [] for i in range(num_leaves)}
    edges["root"] = [f"leaf_{i}" for i in range(num_leaves)]
    weights = {f"leaf_{i}": uw_leaf for i in range(num_leaves)}
    weights["root"] = 10
    return edges, weights


def make_shared_diamond_dag(layers: int = 20, width: int = 4) -> tuple[Dict[str, List[str]], Dict[str, int]]:
    edges: Dict[str, List[str]] = {}
    weights: Dict[str, int] = {}
    for l in range(layers):
        for w in range(width):
            node = f"L{l}_W{w}"
            edges[node] = [] if l == 0 else [f"L{l - 1}_W{j}" for j in range(width)]
            weights[node] = 30
    return edges, weights


def make_adversarial_uw_spike_dag(
    num_normal: int = 80,
    num_spikes: int = 8,
    normal_uw: int = 80,
    spike_uw: int = 1600,
) -> tuple[Dict[str, List[str]], Dict[str, int]]:
    edges: Dict[str, List[str]] = {}
    weights: Dict[str, int] = {}
    children: List[str] = []
    for i in range(num_normal):
        k = f"norm_{i}"
        edges[k] = []
        weights[k] = normal_uw
        children.append(k)
    for j in range(num_spikes):
        k = f"spike_{j}"
        edges[k] = []
        weights[k] = spike_uw
        children.append(k)
    edges["agg_root"] = children
    weights["agg_root"] = 5
    return edges, weights


_KERNEL_BLOCKS_RE = re.compile(r'kernel_exists_blocks_true\s+([A-Za-z0-9_]+).*?zhex_blocks\s+"([^"]*)"', re.S)
_KERNEL_SLICE_RE = re.compile(r'kernel_exists_slice_eq\s+([A-Za-z0-9_]+).*?zhex_list\s+"([^"]*)"', re.S)


def profile_erdos76_lemma2_shards(lemma2_dir: Path, cap_uw: int = 220) -> Dict[str, object]:
    """Scan all `Lvl_*.lean` shards in `jsp-000093-erdos76/Erdos76/Certs/Lemma2/` for real slicing telemetry."""
    shard_files = sorted(lemma2_dir.glob("Lvl_*.lean"))
    sliced_files = 0
    unsliced_decl_count = 0
    slice_decl_count = 0
    post_slice_weights: Dict[str, int] = {}
    reconstructed_pre_slice_weights: Dict[str, int] = {}

    for f in shard_files:
        txt = f.read_text(encoding="utf-8")
        has_slice = "kernel_exists_slice_eq" in txt
        if has_slice:
            sliced_files += 1
        for m in _KERNEL_BLOCKS_RE.finditer(txt):
            decl, payload = m.group(1), m.group(2)
            # Proxy u_w as non-empty comma-separated witness word count inside tree block 0
            tree_blk = payload.split(";", 1)[0]
            uw = 0 if tree_blk in ("", "!") else (tree_blk.count(",") + 1)
            post_slice_weights[f"{f.stem}.{decl}"] = uw
            reconstructed_pre_slice_weights[f"{f.stem}.{decl}"] = uw
            unsliced_decl_count += 1

        grouped_slices: Dict[str, int] = {}
        for m in _KERNEL_SLICE_RE.finditer(txt):
            decl, payload = m.group(1), m.group(2)
            uw = 0 if payload in ("", "!") else (payload.count(",") + 1)
            post_slice_weights[f"{f.stem}.{decl}"] = uw
            base_chunk = re.sub(r"_s\d+$", "", decl)
            grouped_slices[f"{f.stem}.{base_chunk}"] = grouped_slices.get(f"{f.stem}.{base_chunk}", 0) + uw
            slice_decl_count += 1
        for k, total_w in grouped_slices.items():
            reconstructed_pre_slice_weights[k] = total_w

    pre_sum_sq = sum(w * w for w in reconstructed_pre_slice_weights.values())
    post_sum_sq = sum(w * w for w in post_slice_weights.values())
    reduction = (pre_sum_sq / post_sum_sq) if post_sum_sq > 0 else 1.0

    return {
        "total_lvl_shard_files": len(shard_files),
        "sliced_shard_files": sliced_files,
        "unsliced_shard_files": len(shard_files) - sliced_files,
        "monolithic_block_decls": unsliced_decl_count,
        "stateless_slice_decls": slice_decl_count,
        "reconstructed_pre_slice_max_word_count": max(reconstructed_pre_slice_weights.values(), default=0),
        "post_slice_max_word_count": max(post_slice_weights.values(), default=0),
        "reconstructed_pre_slice_sum_words_sq": pre_sum_sq,
        "post_slice_sum_words_sq": post_sum_sq,
        "word_sq_risk_reduction_factor": round(reduction, 3),
        "heuristic_disclaimer": (
            "sum(u_w^2) is reported strictly as a quadratic WHNF cache-pressure risk heuristic; "
            "always benchmark wall time and RSS against pinned checker revisions (e.g. con-ron 88739d4)."
        ),
    }
