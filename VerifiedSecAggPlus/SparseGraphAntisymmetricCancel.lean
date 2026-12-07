import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedSecAggPlus.SparseGraphAntisymmetricCancel

/-- One ordered pair and its reverse contribute opposite masks.
A diagonal index is excluded by the no-self-loop hypothesis. -/
theorem sparse_graph_pairwise_terms_cancel
    {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) (mask : V → V → ℤ)
    (hSym : ∀ u v, adj u v = adj v u)
    (hAnti : ∀ u v, mask u v + mask v u = 0)
    (hNoLoop : ∀ u, adj u u = false) (u v : V) :
    (if adj u v then mask u v else 0) + (if adj v u then mask v u else 0) = 0 := by
  by_cases hEq : u = v
  · subst hEq
    rw [hNoLoop u]
    simp
  · rw [hSym u v]
    cases adj v u with
    | false => simp
    | true =>
      simp
      exact hAnti u v

/-- Iterated sums over a finite vertex set agree with the sum over the product finset. -/
theorem double_sum_eq_product_sum
    {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → ℤ) :
    ∑ u : V, ∑ v : V, f u v =
      ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V), f p.1 p.2 := by
  let k : V × V → ℤ := fun p => f p.1 p.2
  let fiber : V → Finset (V × V) := fun a => Finset.univ.image fun b => (a, b)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset V)) fiber := by
    intro a _ b _ hab
    refine Finset.disjoint_left.2 ?_
    intro p hpA hpB
    rcases Finset.mem_image.1 hpA with ⟨va, -, hpa⟩
    rcases Finset.mem_image.1 hpB with ⟨vb, -, hpb⟩
    apply hab
    exact congrArg Prod.fst (hpa.trans hpb.symm)
  calc
    ∑ u : V, ∑ v : V, f u v = ∑ a : V, ∑ b : V, k (a, b) := rfl
    _ = ∑ a : V, ∑ p ∈ fiber a, k p := by
          apply Finset.sum_congr rfl
          intro a _
          exact (Finset.sum_image (f := k) (fun b _ c _ hbc => congrArg Prod.snd hbc)).symm
    _ = ∑ p ∈ (Finset.univ : Finset V).biUnion fiber, k p := (Finset.sum_biUnion hdisj).symm
    _ = ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V), k p := by
          rw [← Finset.product_eq_biUnion]

/-- Transposing the product index leaves an integer sum unchanged. -/
theorem product_sum_swap
    {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → ℤ) :
    ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V), f p.2 p.1 =
      ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V), f p.1 p.2 := by
  let s : Finset (V × V) := (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)
  have himage : s.image Prod.swap = s := by
    simp [s, Finset.image_swap_product]
  have hinj : Set.InjOn Prod.swap (s : Set (V × V)) :=
    (Prod.swap_injective : Function.Injective (Prod.swap : V × V → V × V)).injOn
  calc
    ∑ p ∈ s, f p.2 p.1 = ∑ p ∈ s, f (Prod.swap p).1 (Prod.swap p).2 := by
      simp [Prod.swap]
    _ = ∑ p ∈ s.image Prod.swap, f p.1 p.2 :=
          (Finset.sum_image (f := fun p => f p.1 p.2) hinj).symm
    _ = ∑ p ∈ s, f p.1 p.2 := by rw [himage]

theorem sparse_graph_antisymmetric_masks_sum_to_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (mask : V → V → ℤ)
    (hSym : ∀ u v, adj u v = adj v u)
    (hAnti : ∀ u v, mask u v + mask v u = 0)
    (hNoLoop : ∀ u, adj u u = false) :
    ∑ u : V, ∑ v : V, (if adj u v then mask u v else 0) = 0 := by
  let term : V → V → ℤ := fun u v => if adj u v then mask u v else 0
  let s : Finset (V × V) := (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)
  let S : ℤ := ∑ p ∈ s, term p.1 p.2
  have hpair : ∀ p : V × V, term p.1 p.2 + term p.2 p.1 = 0 :=
    fun p => sparse_graph_pairwise_terms_cancel adj mask hSym hAnti hNoLoop p.1 p.2
  have hdouble :
      ∑ u : V, ∑ v : V, term u v = S := by
    simpa [S, s, term] using double_sum_eq_product_sum term
  have hswapS : ∑ p ∈ s, term p.1 p.2 = ∑ p ∈ s, term p.2 p.1 := by
    simpa [s] using (product_sum_swap term).symm
  have hSS : S + S = 0 := by
    calc
      S + S = ∑ p ∈ s, term p.1 p.2 + ∑ p ∈ s, term p.1 p.2 := rfl
      _ = ∑ p ∈ s, term p.1 p.2 + ∑ p ∈ s, term p.2 p.1 := by
            nth_rw 2 [hswapS]
      _ = ∑ p ∈ s, (term p.1 p.2 + term p.2 p.1) := (Finset.sum_add_distrib).symm
      _ = ∑ p ∈ s, (0 : ℤ) := by
            apply Finset.sum_congr rfl
            intro p _
            exact hpair p
      _ = 0 := by simp
  have hS : S = 0 := by linarith
  rw [hdouble]
  exact hS

theorem masked_sparse_aggregate_recovers_exact_client_sum
    {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (mask : V → V → ℤ) (x : V → ℤ)
    (hSym : ∀ u v, adj u v = adj v u)
    (hAnti : ∀ u v, mask u v + mask v u = 0)
    (hNoLoop : ∀ u, adj u u = false) :
    ∑ u : V, (x u + ∑ v : V, (if adj u v then mask u v else 0)) = ∑ u : V, x u := by
  rw [Finset.sum_add_distrib]
  have hmasks :
      ∑ u : V, ∑ v : V, (if adj u v then mask u v else 0) = 0 :=
    sparse_graph_antisymmetric_masks_sum_to_zero adj mask hSym hAnti hNoLoop
  rw [hmasks]
  abel

theorem self_mask_plus_recovered_self_mask_cancels_for_online_survivors
    (x b pairMask : ℤ) : (x + b + pairMask) - b = x + pairMask := by
  ring

end VerifiedSecAggPlus.SparseGraphAntisymmetricCancel
