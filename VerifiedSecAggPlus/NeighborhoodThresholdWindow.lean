import Mathlib.Algebra.Group.Basic

/-!
Local `k`-neighborhood Shamir security-versus-liveness window for SecAgg+.

A threshold `t` is feasible when colluding neighbors sit strictly below `t`
(`corrupt < t`) and the online neighborhood still meets `t` (`t ≤ k - drop`).
-/

namespace VerifiedSecAggPlus.NeighborhoodThresholdWindow

/-- Under `corrupt + drop ≤ k`, a feasible Shamir threshold exists
if and only if `corrupt + drop < k`. The witness is `t = corrupt + 1`. -/
theorem local_shamir_threshold_exists_iff_corrupt_plus_drop_lt_k
    (k corrupt drop : ℕ) (hBound : corrupt + drop ≤ k) :
    (∃ t : ℕ, corrupt < t ∧ t ≤ k - drop) ↔ corrupt + drop < k := by
  constructor
  · rintro ⟨t, hCorrupt, hAlive⟩
    omega
  · intro hSlack
    refine ⟨corrupt + 1, ?_, ?_⟩
    · omega
    · omega

/-- Fifteen colluding neighbors learn nothing from a `31`-of-`60` sharing,
while forty-five online neighbors (`60 - 15`) still reconstruct every dropped mask. -/
theorem one_third_corrupt_one_third_dropout_admits_half_k_threshold :
    let k : ℕ := 60
    let corrupt : ℕ := 15
    let drop : ℕ := 15
    let t : ℕ := 31
    corrupt < t ∧ t ≤ k - drop := by
  decide

/-- Neighbors strictly below the threshold are missing at least one share. -/
theorem corrupt_neighbors_strictly_below_t_lack_at_least_one_share
    (corrupt t : ℕ) (hBelow : corrupt < t) : 1 ≤ t - corrupt := by
  omega

end VerifiedSecAggPlus.NeighborhoodThresholdWindow
