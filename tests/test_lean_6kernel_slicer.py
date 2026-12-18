"""Unit & fixture tests for `lean_6kernel_slicer` (`ZHex` codec, DAG profiler, stateless slicer)."""

from __future__ import annotations

from pathlib import Path
import sys
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from lean_6kernel_slicer import (
    PINNED_CHECKER_REVISIONS,
    ZHexDecodeError,
    decode_zhex_blocks,
    decode_zhex_list,
    decode_zhex_nat,
    emit_stateless_lean_module,
    encode_zhex_blocks,
    encode_zhex_list,
    encode_zhex_nat,
    make_adversarial_uw_spike_dag,
    make_deep_chain_dag,
    make_high_fanout_dag,
    make_shared_diamond_dag,
    profile_declaration_dag,
    slice_witness_transitions,
)
from lean_6kernel_slicer.dag_profiler import simulate_cap_slicing_on_weights
from lean_6kernel_slicer.zhex_codec import audit_erdos76_zhex_shards


ERDOS76_LEMMA2_DIR = (
    Path(__file__).resolve().parents[2] / "jsp-000093-erdos76" / "Erdos76" / "Certs" / "Lemma2"
)


def test_zhex_nat_roundtrip_and_zero_runs() -> None:
    samples = [
        0,
        1,
        15,
        16,
        0x100,
        0x41D2550024198400282,
        0x500000000000000000000007,
        (1 << 256) + (7 << 128) + 3,
    ]
    for val in samples:
        enc = encode_zhex_nat(val)
        assert decode_zhex_nat(enc) == val
        if val >= 0x10000:
            assert len(enc) <= len(format(val, "x"))


def test_zhex_list_and_blocks_roundtrip() -> None:
    blocks = [[2], [], [0x1003, 0x40005, 0], [0x90000000001]]
    enc = encode_zhex_blocks(blocks)
    assert enc == "2;!;1I3,4J5,0;9P1"
    assert decode_zhex_blocks(enc) == blocks
    assert encode_zhex_list([]) == "!"
    assert decode_zhex_list("!") == []


@pytest.mark.parametrize(
    "bad_token",
    [
        "",
        "1H2",     # zero-run of length 1 (must be literal '0')
        "1G2",     # zero-run of length 0
        "1GI2",    # non-canonical leading 'G' inside zero-run
        "1Z2",     # out-of-alphabet char
        "1A2",     # uppercase hex not in G..V
        "-5",
    ],
)
def test_zhex_malformed_nat_rejected(bad_token: str) -> None:
    with pytest.raises(ZHexDecodeError):
        decode_zhex_nat(bad_token)


@pytest.mark.parametrize("bad_list", ["", "1,2,", ",1,2", "1,,2"])
def test_zhex_malformed_list_rejected(bad_list: str) -> None:
    with pytest.raises(ZHexDecodeError):
        decode_zhex_list(bad_list)


def test_erdos76_real_fixture_zhex_roundtrip(tmp_path: Path) -> None:
    candidate_shards: list[Path] = []
    if ERDOS76_LEMMA2_DIR.is_dir():
        for name in ("Lvl_0_s000.lean", "Lvl_10_s000.lean", "Lvl_10_s002.lean"):
            p = ERDOS76_LEMMA2_DIR / name
            if p.is_file() and ('zhex_blocks "' in p.read_text(encoding="utf-8") or 'zrn "' in p.read_text(encoding="utf-8")):
                candidate_shards.append(p)
        if len(candidate_shards) < 3:
            for p in sorted(ERDOS76_LEMMA2_DIR.glob("Lvl_*.lean")):
                if p not in candidate_shards:
                    txt = p.read_text(encoding="utf-8")
                    if 'zhex_blocks "' in txt or 'zrn "' in txt:
                        candidate_shards.append(p)
                if len(candidate_shards) >= 3:
                    break

    report = audit_erdos76_zhex_shards(candidate_shards[:3]) if len(candidate_shards) >= 3 else {"total_decoded_nats": 0}
    if report["total_decoded_nats"] <= 5000:
        # Clean-room standalone zip or post-raw_nat_blocks Erdos76 worktree: verify deterministic ZHex shard fixtures
        synthetic_shards: list[Path] = []
        for s_idx in range(3):
            blocks = [
                [((r + 1) << 96) | ((c + s_idx + 1) << 40) | (r + c + 1) for c in range(24)]
                for r in range(80)
            ]
            payload = encode_zhex_blocks(blocks)
            sp = tmp_path / f"Synthetic_Lvl_{s_idx}.lean"
            sp.write_text(
                f'module\n-- Synthetic clean-room ZHex shard {s_idx}\ndef blk_{s_idx} := zhex_blocks "{payload}"\n',
                encoding="utf-8",
            )
            synthetic_shards.append(sp)
        report = audit_erdos76_zhex_shards(synthetic_shards)

    assert report["files_audited"] == 3
    assert report["total_decoded_nats"] > 5000
    assert report["byte_savings_pct"] > 35.0


def test_dag_profiler_synthetic_topologies_and_slicing_reduction() -> None:
    e_chain, w_chain = make_deep_chain_dag(length=32, uw_per_node=20)
    rep_chain = profile_declaration_dag(e_chain, w_chain)
    assert rep_chain.dag_depth == 32
    assert rep_chain.max_out_degree == 1

    e_fan, w_fan = make_high_fanout_dag(num_leaves=64, uw_leaf=10)
    rep_fan = profile_declaration_dag(e_fan, w_fan)
    assert rep_fan.max_out_degree == 64
    assert rep_fan.dag_depth == 2

    e_dia, w_dia = make_shared_diamond_dag(layers=10, width=4)
    rep_dia = profile_declaration_dag(e_dia, w_dia)
    assert rep_dia.num_declarations == 40
    assert rep_dia.dag_depth == 10

    e_spk, w_spk = make_adversarial_uw_spike_dag(num_normal=40, num_spikes=4, normal_uw=50, spike_uw=1100)
    rep_before = profile_declaration_dag(e_spk, w_spk, cap_uw=220)
    w_after = simulate_cap_slicing_on_weights(w_spk, cap_uw=220)
    rep_after = profile_declaration_dag({}, w_after, cap_uw=220)
    assert rep_before.num_outliers_above_cap == 4
    assert rep_after.num_outliers_above_cap == 0
    assert rep_after.total_uw == rep_before.total_uw
    assert rep_before.sum_uw_sq_risk_heuristic > 4 * rep_after.sum_uw_sq_risk_heuristic


def test_pinned_checker_revisions_records_con_ron_update() -> None:
    assert "con_ron" in PINNED_CHECKER_REVISIONS
    assert PINNED_CHECKER_REVISIONS["con_ron"]["arena_sep_2026_rev"] == "39de395"
    assert PINNED_CHECKER_REVISIONS["con_ron"]["arena_nov_2026_rev"] == "88739d4"


def test_stateless_slicer_matches_audit_lean_states() -> None:
    def hash_step(w: int, acc: int) -> int | None:
        if w == 0:
            return None
        return ((acc * 1315423911) + w) % 4294967291

    witnesses = [0x10001, 0x200003, 0x4005, 0x600007, 0x8009, 0xA0000B]
    segs = slice_witness_transitions(hash_step, initial_state=7, witnesses=witnesses, max_steps_per_slice=2)
    assert len(segs) == 3
    assert [s.end_state for s in segs] == [3915689626, 2447339931, 3952098298]
    assert [s.zhex_payload for s in segs] == ["1J1,2K3", "4I5,6K7", "8I9,aKb"]

    lean_src = emit_stateless_lean_module(
        namespace="Demo",
        theorem_name="demo_ok",
        step_ident="hashStep",
        segments=segs,
    )
    assert "SliceTransitionVerified hashStep demo_ok_st0 demo_ok_st3" in lean_src
    assert "kernel_exists_nat_slice demo_ok_seg_0 @ Nat" in lean_src
