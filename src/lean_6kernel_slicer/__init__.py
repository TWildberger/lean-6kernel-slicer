"""Standalone 6-Kernel Proof Compression & Stateless Replay Toolkit (`lean_6kernel_slicer`)."""

from .zhex_codec import (
    ZHexDecodeError,
    decode_zhex_blocks,
    decode_zhex_list,
    decode_zhex_nat,
    encode_zhex_blocks,
    encode_zhex_list,
    encode_zhex_nat,
)
from .dag_profiler import (
    PINNED_CHECKER_REVISIONS,
    DAGProfileReport,
    make_adversarial_uw_spike_dag,
    make_deep_chain_dag,
    make_high_fanout_dag,
    make_shared_diamond_dag,
    profile_declaration_dag,
    profile_erdos76_lemma2_shards,
)
from .lemma_slicer import (
    SliceSegment,
    emit_stateless_lean_module,
    slice_witness_transitions,
)

__all__ = [
    "ZHexDecodeError",
    "encode_zhex_nat",
    "decode_zhex_nat",
    "encode_zhex_list",
    "decode_zhex_list",
    "encode_zhex_blocks",
    "decode_zhex_blocks",
    "PINNED_CHECKER_REVISIONS",
    "DAGProfileReport",
    "profile_declaration_dag",
    "profile_erdos76_lemma2_shards",
    "make_deep_chain_dag",
    "make_high_fanout_dag",
    "make_shared_diamond_dag",
    "make_adversarial_uw_spike_dag",
    "SliceSegment",
    "slice_witness_transitions",
    "emit_stateless_lean_module",
]
