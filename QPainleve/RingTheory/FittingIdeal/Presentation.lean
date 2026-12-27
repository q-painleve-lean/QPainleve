/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module
import TauCeti.LinearAlgebra.Basis.Fin

public import TauCeti.RingTheory.FittingIdeal.Matrix
import TauCeti.RingTheory.FittingIdeal.Projective.Basic
import TauCeti.RingTheory.FittingIdeal.Span

/-!
# Exact rank conditions for a presentation over a local ring

A unit ideal of minors and vanishing of the next larger minors impose
freeness of the cokernel, including over rings with nilpotents.
-/

public section

open Module LinearMap TauCeti

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- Over a local ring, a finite module is free of rank w exactly when its
Fitting ideals jump from zero to the unit ideal at w. -/
theorem TauCeti.nonempty_basis_iff_fittingIdeal [Module.Finite R M] (w : ℕ) :
    Nonempty (Basis (Fin w) R M) ↔
      fittingIdeal R M w = ⊤ ∧ ∀ k < w, fittingIdeal R M k = ⊥ := by
  constructor
  · rintro ⟨e⟩
    let := Free.of_basis e
    have he := e.finrank_eq_of_fin
    exact ⟨fittingIdeal_eq_top_iff_finrank_le.mpr he.le,
      fun k hk ↦ fittingIdeal_eq_bot_of_lt_finrank (hk.trans_eq he.symm)⟩
  · rintro ⟨hw, h⟩
    have : Free R M := free_of_forall_fittingIdeal_eq_bot_or_eq_top fun k ↦ by
      rcases lt_or_ge k w with hk | hk
      · exact Or.inl (h k hk)
      · exact Or.inr (top_unique (hw ▸ fittingIdeal_monotone R M hk))
    have he : finrank R M = w := by
      apply le_antisymm (fittingIdeal_eq_top_iff_finrank_le.mp hw)
      by_contra! hlt
      exact bot_ne_top ((h _ hlt).symm.trans (fittingIdeal_eq_top_iff_finrank_le.mpr le_rfl))
    exact ⟨Module.finBasisOfFinrankEq R M he⟩

/-- Test freeness on the kernel of any finite free cover. The relation
submodule need not be finitely generated. -/
theorem TauCeti.nonempty_basis_iff_minorsIdeal_ker {F : Type*} [AddCommGroup F] [Module R F]
    [Free R F] [Module.Finite R F] {q : F →ₗ[R] M} (hq : Function.Surjective q) (w : ℕ) :
    Nonempty (Basis (Fin w) R M) ↔ w ≤ finrank R F ∧
      (ker q).minorsIdeal (finrank R F - w) = ⊤ ∧
      (ker q).minorsIdeal (finrank R F - w + 1) = ⊥ := by
  have := Module.Finite.of_surjective q hq
  have he := fittingIdeal_eq_minorsIdeal_ker hq
  rw [nonempty_basis_iff_fittingIdeal, he]
  constructor
  · rintro ⟨hw, hk⟩
    have hl : w ≤ finrank R F := by
      by_contra! hlt
      exact bot_ne_top ((hk _ hlt).symm.trans (fittingIdeal_eq_top_of_surjective hq le_rfl))
    refine ⟨hl, hw, ?_⟩
    by_cases hz : w = 0
    · refine eq_bot_iff.mpr ((Submodule.minorsIdeal_mono le_top _).trans ?_)
      rw [Submodule.minorsIdeal_top_eq_bot_of_finrank_lt]
      rw [hz]
      omega
    · rw [show finrank R F - w + 1 = finrank R F - (w - 1) by omega, ← he]
      exact hk _ (by omega)
  · rintro ⟨hl, hw, hk⟩
    refine ⟨hw, fun k hlt ↦ ?_⟩
    rw [he]
    exact eq_bot_iff.mpr (((ker q).minorsIdeal_antitone
      (show finrank R F - w + 1 ≤ finrank R F - k by omega)).trans_eq hk)

/-- For a presentation with r generators, freeness of rank w is the exact
rank r − w condition on the relation matrix. -/
theorem Function.Exact.nonempty_basis_iff_minorsIdeal {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ R} {q : (ι → R) →ₗ[R] M} (h : Function.Exact A.mulVecLin q)
    (hq : Function.Surjective q) (w : ℕ) :
    Nonempty (Basis (Fin w) R M) ↔ w ≤ Fintype.card ι ∧
      (range A.mulVecLin).minorsIdeal (Fintype.card ι - w) = ⊤ ∧
      (range A.mulVecLin).minorsIdeal (Fintype.card ι - w + 1) = ⊥ := by
  rw [nonempty_basis_iff_minorsIdeal_ker hq, h.linearMap_ker_eq,
    Module.finrank_fintype_fun_eq_card]
