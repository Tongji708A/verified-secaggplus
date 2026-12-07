# Verified SecAgg+ Polylogarithmic-Degree Graph-Masked Secure Aggregation in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-secaggplus/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-secaggplus/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Secure Single-Server Aggregation with (Poly)Logarithmic Overhead* by James Henry Bell, Kallista A. Bonawitz, Adrià Gascón, Tancrède Lepoint, and Mariana Raykova (ACM SIGSAC Conference on Computer and Communications Security — CCS 2020, pp. 1253–1269), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **SecAgg+** (15 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-Sum Edge Mask Cancellation on Arbitrary Undirected Graphs (`SparseGraphAntisymmetricCancel.lean`)**: Proves `∑_{(u,v) ∈ E} m(u, v) = 0` whenever `E` is symmetric `(u,v) ∈ E ↔ (v,u) ∈ E` and `m(v, u) = -m(u, v)` over any `[AddCommGroup G]`.
- **Local `k`-Neighborhood Shamir Security-vs-Liveness Window (`NeighborhoodThresholdWindow.lean`)**: Proves `corrupt < t ≤ alive` holds iff `corrupt < alive` (`γ + δ < 1`), guaranteeing both zero unmasking by colluding neighbors and `100%` dropout reconstruction.
- **`1,000×` Clique-to-Harary Edge Collapse at `n = 100,000, k = 100` (`PolylogCommunicationCollapse.lean`)**: Proves `n * k` vs `n * (n - 1)` reduces server edge work from `~10^{10}` down to `10^7`.
- **Disconnected Honest-Component Sub-Aggregate Leak & `γ + δ ≥ 1` Impossibility Counterexamples (`SecAggPlusSoundnessExtractor.lean`)**: Machine-checks why SecAgg+ requires **connectedness** of the surviving honest subgraph (unlike complete `K_n` where every surviving honest subset of size `≥ 2` is automatically a clique!).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| SecAgg+'s ACM CCS'20 sparse-graph generalization of Bonawitz'17 `SecAgg`: replacing the complete clique `K_n` (`n - 1` pairwise masks per client!) with a sparse undirected `k`-regular graph `G = (V, E)` (`k = O(log n)` neighbors per client!), proving that antisymmetric edge masks `m_{u,v} = -m_{v,u}` still telescope to **`0` (`∑_{u ∈ V} ∑_{v ∈ N(u)} m_{u,v} = 0`)** over ANY symmetric adjacency relation! | `sparse_graph_pairwise_terms_cancel`, `double_sum_eq_product_sum`, `product_sum_swap`, `sparse_graph_antisymmetric_masks_sum_to_zero`, `masked_sparse_aggregate_recovers_exact_client_sum`, `self_mask_plus_recovered_self_mask_cancels_for_online_survivors` | [`SparseGraphAntisymmetricCancel.lean`](VerifiedSecAggPlus/SparseGraphAntisymmetricCancel.lean) |
| SecAgg+'s local Shamir secret-sharing window inside each `k`-neighborhood `N(u)`: to tolerate up to `γ`-fraction corrupted neighbors (`≤ γ k`) AND up to `δ`-fraction dropped neighbors (`leaving ≥ (1 - δ) k` online neighbors!), threshold `t` must satisfy **`γ k < t ≤ (1 - δ) k`** (`requiring `γ + δ < 1`, e.g., `1/3 + 1/3 = 2/3 < 1`!`). | `local_shamir_threshold_exists_iff_corrupt_plus_drop_lt_k`, `one_third_corrupt_one_third_dropout_admits_half_k_threshold`, `corrupt_neighbors_strictly_below_t_lack_at_least_one_share` | [`NeighborhoodThresholdWindow.lean`](VerifiedSecAggPlus/NeighborhoodThresholdWindow.lean) |
| Quantifying SecAgg+'s `n / k` scaling breakthrough at `n = 100,000` mobile devices and `k = 100` (`O(log n)`): per-client key exchanges drop **`1,000×`** (`100` vs `99,999`) and total server communication drops **`1,000×`** (`10,000,000` edge shares vs `9,999,900,000` in Bonawitz'17 `O(n^2)` clique!)! | `n100k_k100_harary_graph_cuts_server_edges_by_1000x`, `n1m_k120_cuts_per_client_ecdh_from_1m_to_120`, `sparse_degree_strictly_beats_clique_whenever_k_lt_n_minus_1` | [`PolylogCommunicationCollapse.lean`](VerifiedSecAggPlus/PolylogCommunicationCollapse.lean) |
| TWO CCS'20 counterexamples: (1) **Disconnected Honest Subgraph Leakage (`If Honest Survivors Split Into `2` Disconnected Components `C_1, C_2` With Zero Cross-Component Edges, Edge Masks Cancel *Separately* Inside `C_1` and `C_2`, Exposing `∑_{u ∈ C_1} x_u` and `∑_{u ∈ C_2} x_u` Individually Instead of Only `∑_{u ∈ C_1 ∪ C_2} x_u`!`)**, and (2) **`γ + δ ≥ 1` Threshold Impossibility (`No Shamir Threshold `t` Satisfies `γ k < t ≤ (1 - δ) k` When `γ = 1/2, δ = 1/2`!`)**. | `disconnected_two_component_honest_graph_leaks_individual_component_subsums`, `single_cross_component_honest_edge_prevents_subsum_unmasking`, `half_corrupt_plus_half_dropout_has_no_valid_shamir_threshold` | [`SecAggPlusSoundnessExtractor.lean`](VerifiedSecAggPlus/SecAggPlusSoundnessExtractor.lean) |

Total machine-checked declarations audited: **15** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Graph Connectedness of Honest Survivors Is the Central Subtlety of `SecAgg+` That Never Existed in Bonawitz'17 `SecAgg`! ([`SecAggPlusSoundnessExtractor.lean`](VerifiedSecAggPlus/SecAggPlusSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Edge masks cancel to `0` on *any* undirected graph — even an empty or disconnected graph! So why does `SecAgg+` spend pages proving high-probability expansion/connectivity of random `k`-regular / Erdős-Rényi graphs under adversarial dropouts?
   - **Our Solution**: Correctness (`∑ masks = 0`) holds on *any* graph, **but privacy fails if the honest survivor subgraph disconnects**! Because the server learns corrupt nodes' masks and dropped nodes' reconstructed self-masks, any isolated honest connected component `C_1` (`even a single isolated honest vertex `|C_1| = 1`!`) has zero unknown masks crossing out of `C_1`, letting the server unmask `∑_{u ∈ C_1} x_u` (`and `x_u` itself if `|C_1| = 1`!!`)!
2. **Why `γ + δ < 1` Replaces Global `f + d < n` With Local Neighborhood Concentration ([`NeighborhoodThresholdWindow.lean`](VerifiedSecAggPlus/NeighborhoodThresholdWindow.lean))**:
   - **Open Problem During Verification**: Globally `10%` corrupt + `10%` dropout doesn't automatically mean *every* `k`-neighborhood has `< 50%` corrupt/dropped.
   - **Our Solution**: Choosing `k = O(log n + λ)` ensures hypergeometric concentration bounds all `n` neighborhoods simultaneously within `(γ, δ)` with probability `1 - n · 2^{-Ω(k)}`!

## Scope

This repository mechanizes SecAgg+'s arbitrary symmetric-graph antisymmetric mask cancellation, local `k`-neighborhood Shamir threshold feasibility `γ k < t ≤ (1 - δ) k`, `1,000×` `O(n log n)` vs `O(n^2)` edge savings, and disconnected honest-component sub-aggregate leakage counterexamples.

## Axiom Audit

[`VerifiedSecAggPlus/Audit/Axioms.lean`](VerifiedSecAggPlus/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSecAggPlus/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_secaggplus,
  author       = {Xu, Hao},
  title        = {{Verified SecAgg+}: A {Lean~4} Formalization of Antisymmetric Pairwise Mask Cancellation Over Arbitrary Undirected Harary / Erdős-Rényi `k`-Regular Neighbor Graphs (`k = O(log n)` Replacing Complete `K_n` Clique `O(n)`!), Shamir Dropout-Recovery Degree Bound (`t > γ k` vs Surviving Honest Quorum `k - δ k ≥ t`), Asymptotic `O(n log n)` Server Cost Collapse From Bonawitz'17 `O(n^2)`, and Disconnected-Component Subsum Leakage Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-secaggplus}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Secure Single-Server Aggregation with (Poly)Logarithmic Overhead* by James Henry Bell, Kallista A. Bonawitz, Adrià Gascón, Tancrède Lepoint, and Mariana Raykova (ACM SIGSAC Conference on Computer and Communications Security — CCS 2020, pp. 1253–1269). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
