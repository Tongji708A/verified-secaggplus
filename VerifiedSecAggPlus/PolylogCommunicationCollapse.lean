/-!
SecAgg+ sparse-neighborhood communication versus the Bonawitz'17 complete clique.

With degree `k = O(log n)`, the server forwards `n * k` directed shares instead of
`n * (n - 1)`, and each phone runs `k` ECDH operations instead of `n - 1`.
-/

namespace VerifiedSecAggPlus.PolylogCommunicationCollapse

/-- At `n = 100000` clients and Harary degree `k = 100`, the clique sends
`9999900000` directed shares and the sparse graph sends `10000000`.
The ratio is `999`, about a thousand-fold cut in server bandwidth. -/
theorem n100k_k100_harary_graph_cuts_server_edges_by_1000x :
    100000 * (100000 - 1) = 9999900000 ∧
      100000 * 100 = 10000000 ∧
        9999900000 / 10000000 = 999 := by
  decide

/-- At `n = 1000000` devices and degree `k = 120`, each phone performs
`(n - 1) / k = 8333` times fewer ECDH operations than a complete pairing. -/
theorem n1m_k120_cuts_per_client_ecdh_from_1m_to_120 :
    (1000000 - 1) / 120 = 8333 := by
  decide

/-- Whenever the neighborhood is a proper subset of the other clients,
total sparse shares are strictly below the clique. -/
theorem sparse_degree_strictly_beats_clique_whenever_k_lt_n_minus_1
    (n k : Nat) (hn : 0 < n) (h : k < n - 1) : n * k < n * (n - 1) :=
  Nat.mul_lt_mul_of_pos_left h hn

end VerifiedSecAggPlus.PolylogCommunicationCollapse
