/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.RelativeDimension.Height
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Variation.Basic

/-! # Index variation for simultaneous changes of labelled heights

A cut at height `l` for label `j` becomes a cut at `l + h` in the old
numbering. Compare the two flags from a common deeper step. Each flag
can list the occurrences in any order. The ambient index sees only the
weighted net shift. Stability also sees the induced flags on subspaces.
-/

public section

open LinearMap Module

namespace Submodule

variable {K M I : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)] {d : ∀ i, J i → ℕ}
    {n m : I → ℕ}
    {F : ∀ i, Fin (n i + 1) → Submodule K M} {G : ∀ i, Fin (m i + 1) → Submodule K M}
    {l u : ∀ i, J i → ℤ}

/-- The diagonal index of the whole module changes by minus the
weighted height shift. In particular a time of weight zero preserves
the index, even if the new flags have different numbers of factors. -/
theorem index_pi_mkQ_of_height_shift (h : ∀ i, J i → ℤ)
    (e : ∀ i, Fin (n i) ≃ Σ j, Set.Ico (l i j) (u i j))
    (e' : ∀ i, Fin (m i) ≃ Σ j, Set.Ico (l i j + h i j) (u i j))
    (hl : l ≤ u) (hh : l + h ≤ u)
    (he : ∀ i, F i 0 = G i 0) (hm : ∀ i, Monotone (F i)) (hm' : ∀ i, Monotone (G i))
    (hf : ∀ i (r : Fin (n i)), Module.Finite K ((F i r.succ).Subquotient (F i r.castSucc)))
    (hg : ∀ i (r : Fin (m i)), Module.Finite K ((G i r.succ).Subquotient (G i r.castSucc)))
    (hr : ∀ i (r : Fin (n i)),
      finrank K ((F i r.succ).Subquotient (F i r.castSucc)) = d i (e i r).1)
    (hr' : ∀ i (r : Fin (m i)),
      finrank K ((G i r.succ).Subquotient (G i r.castSucc)) = d i (e' i r).1)
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ (F i (Fin.last (n i))).mkQ))]
    [FiniteDimensional K ((∀ i, M ⧸ F i (Fin.last (n i))) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ (F i (Fin.last (n i))).mkQ))] :
    (LinearMap.pi fun i ↦ (G i (Fin.last (m i))).mkQ).index =
      (LinearMap.pi fun i ↦ (F i (Fin.last (n i))).mkQ).index - ∑ i, ∑ j, h i j * d i j := by
  have hc (i) : (F i (Fin.last _)).Commensurable (G i (Fin.last _)) := by
    have hp := Commensurable.of_flag (hm i) (hf i)
    rw [he i] at hp
    exact hp.symm.trans (Commensurable.of_flag (hm' i) (hg i))
  rw [index_pi_mkQ_eq_add_sum_lengthIndex hc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Pi.add_apply, add_sub_cancel_left] using
    lengthIndex_eq_neg_sum_shift (l' := l i + h i)
      (e i) (e' i) (hl i) (hh i) (he i) (hm i) (hm' i) (hf i) (hg i) (hr i) (hr' i)

end Submodule
