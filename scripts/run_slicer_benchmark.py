"""Generate reproducible benchmark & artifact-byte summary for `lean-6kernel-slicer`."""

from __future__ import annotations

import json
import resource
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from lean_6kernel_slicer.dag_profiler import (  # noqa: E402
    PINNED_CHECKER_REVISIONS,
    make_adversarial_uw_spike_dag,
    make_deep_chain_dag,
    make_high_fanout_dag,
    make_shared_diamond_dag,
    profile_declaration_dag,
    profile_erdos76_lemma2_shards,
    simulate_cap_slicing_on_weights,
)
from lean_6kernel_slicer.zhex_codec import audit_erdos76_zhex_shards  # noqa: E402


def main() -> None:
    t0 = time.perf_counter()
    erdos76_lemma2 = ROOT.parent / "jsp-000093-erdos76" / "Erdos76" / "Certs" / "Lemma2"
    all_lvl_shards = sorted(erdos76_lemma2.glob("Lvl_*.lean"))

    zhex_summary = audit_erdos76_zhex_shards(all_lvl_shards[:25])
    slicing_summary = profile_erdos76_lemma2_shards(erdos76_lemma2, cap_uw=220)

    synthetic = {}
    for label, (edges, weights) in [
        ("deep_chain_64", make_deep_chain_dag(64, 25)),
        ("high_fanout_128", make_high_fanout_dag(128, 15)),
        ("shared_diamond_20x4", make_shared_diamond_dag(20, 4)),
        ("adversarial_uw_spike_pre_slice", make_adversarial_uw_spike_dag(80, 8, 80, 1600)),
    ]:
        synthetic[label] = profile_declaration_dag(edges, weights, cap_uw=220).to_dict()

    _, w_spk = make_adversarial_uw_spike_dag(80, 8, 80, 1600)
    synthetic["adversarial_uw_spike_post_slice"] = profile_declaration_dag(
        {}, simulate_cap_slicing_on_weights(w_spk, cap_uw=220), cap_uw=220
    ).to_dict()

    build_lib = ROOT / ".lake" / "build" / "lib" / "lean"
    artifact_bytes = {}
    if build_lib.is_dir():
        for p in sorted(build_lib.rglob("*")):
            if p.is_file() and p.suffix in (".olean", ".private", ".ilean"):
                artifact_bytes[str(p.relative_to(build_lib))] = p.stat().st_size
        # Also include `.olean.private` files (whose suffix is `.private`)
        for p in sorted(build_lib.rglob("*.olean.private")):
            artifact_bytes[str(p.relative_to(build_lib))] = p.stat().st_size

    wall_s = round(time.perf_counter() - t0, 4)
    # macOS ru_maxrss is in bytes
    peak_rss_mb = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024 * 1024), 2)

    report = {
        "toolkit": "lean-6kernel-slicer",
        "version": "0.1.0",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "lean_audit_axioms_used": [],
        "pinned_checker_revisions": PINNED_CHECKER_REVISIONS,
        "erdos76_zhex_25_shard_sample": zhex_summary,
        "erdos76_full_340_shard_slicing_profile": slicing_summary,
        "synthetic_stress_dags": synthetic,
        "lean_build_artifact_bytes": artifact_bytes,
        "python_profiler_runtime": {
            "wall_time_seconds": wall_s,
            "peak_rss_mb": peak_rss_mb,
        },
    }

    out_dir = ROOT / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "slicer_benchmark_summary.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path.name}: wall={wall_s}s, rss={peak_rss_mb}MB")
    print("Erdos76 25-shard ZHex byte savings (%):", zhex_summary["byte_savings_pct"])
    print("Erdos76 full shard slicing sum(w^2) reduction:", slicing_summary["word_sq_risk_reduction_factor"])


if __name__ == "__main__":
    main()
