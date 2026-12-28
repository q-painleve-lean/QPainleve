/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Height
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Variation.Basic

/-! # Index variation for simultaneous changes of labelled heights

A cut at height `l` for label `j` becomes a cut at `l + h` in the old
numbering. Compare the two flags from a common deeper step. Each flag
can list the occurrences in any order. The ambient index sees only the
weighted net shift. Stability also sees the induced flags on subspaces.
-/

public section

open LinearMap Module Submodule

namespace QPainleve.ToricQConnection.Filtration

variable {K M I : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)] {d : ∀ i, J i → ℕ}
    {L P Q : I → Submodule K M} {n m : I → ℕ}
    {T T' : I → Module.End K M} {c : ∀ i, Fin (n i) → K} {c' : ∀ i, Fin (m i) → K}
    {F : ∀ i, Fin (n i + 1) → Submodule K M} {G : ∀ i, Fin (m i + 1) → Submodule K M}
    {l u : ∀ i, J i → ℤ}

/-- The diagonal index of the whole module changes by minus the
weighted height shift. In particular a time of weight zero preserves
the index, even if the new flags have different numbers of factors. -/
theorem index_pi_mkQ_of_height_shift (h : ∀ i, J i → ℤ)
    (e : ∀ i, Fin (n i) ≃ Σ j, Set.Ico (l i j) (u i j))
    (e' : ∀ i, Fin (m i) ≃ Σ j, Set.Ico (l i j + h i j) (u i j))
    (hl : l ≤ u) (hh : l + h ≤ u)
    (hp : ∀ i, IsScalarFlag (T i) (c i) (fun r ↦ d i (e i r).1) (L i) (P i) (F i))
    (hq : ∀ i, IsScalarFlag (T' i) (c' i) (fun r ↦ d i (e' i r).1) (L i) (Q i) (G i))
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ (P i).mkQ))]
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ))] :
    (LinearMap.pi fun i ↦ (Q i).mkQ).index =
      (LinearMap.pi fun i ↦ (P i).mkQ).index - ∑ i, ∑ j, h i j * d i j := by
  have hc (i) := (hp i).commensurable.symm.trans (hq i).commensurable
  rw [index_pi_mkQ_eq_add_sum_lengthIndex hc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Pi.add_apply, add_sub_cancel_left] using
    IsScalarFlag.lengthIndex_eq_neg_sum_shift (l' := l i + h i)
      (e i) (e' i) (hl i) (hh i) (hp i) (hq i)

end QPainleve.ToricQConnection.Filtration
