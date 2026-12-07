import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedSecAggPlus.SecAggPlusSoundnessExtractor

/-- Two honest components with no edge between them.
Component A is the pair `{0, 1}` with opposite masks `+m` and `-m`.
Component B is the pair `{2, 3}` with opposite masks `+m'` and `-m'`.
Summing only Component A's masked uploads recovers `x0 + x1` in the clear,
separately from the full honest sum `x0 + x1 + x2 + x3`.
A one-client component is the same phenomenon: its upload is the input itself. -/
theorem disconnected_two_component_honest_graph_leaks_individual_component_subsums
    (x0 x1 x2 x3 m m' : ℤ) :
    ((x0 + m) + (x1 - m) = x0 + x1) ∧
    ((x2 + m') + (x3 - m') = x2 + x3) ∧
    ((x0 + m) + (x1 - m) + ((x2 + m') + (x3 - m')) = x0 + x1 + x2 + x3) ∧
    (x0 + (0 : ℤ) = x0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · ring

/-- One honest cross-edge `1 ↔ 2` carrying a nonzero mask `mCross`
leaves that mask in Component A's partial sum, so the server no longer
recovers `x0 + x1`. -/
theorem single_cross_component_honest_edge_prevents_subsum_unmasking
    (x0 x1 m mCross : ℤ) (hCross : mCross ≠ 0) :
    (x0 + m) + (x1 - m + mCross) = (x0 + x1) + mCross ∧
    (x0 + m) + (x1 - m + mCross) ≠ x0 + x1 := by
  have hMasked : (x0 + m) + (x1 - m + mCross) = (x0 + x1) + mCross := by
    ring
  refine ⟨hMasked, ?_⟩
  intro hPlain
  have hShift : (x0 + x1) + mCross = x0 + x1 := hMasked.symm.trans hPlain
  have hCancel : mCross = (x0 + x1) + mCross - (x0 + x1) := by
    ring
  have hZero : mCross = 0 := by
    rw [hCancel, hShift]
    ring
  exact hCross hZero

/-- With `k = 60` clients, `30` corrupt and `30` dropouts, the Shamir window
`corrupt < t ≤ k - drop` is empty. -/
theorem half_corrupt_plus_half_dropout_has_no_valid_shamir_threshold :
    ¬ ∃ t : ℕ, 30 < t ∧ t ≤ 60 - 30 := by
  intro ⟨t, hLow, hHigh⟩
  omega

end VerifiedSecAggPlus.SecAggPlusSoundnessExtractor
