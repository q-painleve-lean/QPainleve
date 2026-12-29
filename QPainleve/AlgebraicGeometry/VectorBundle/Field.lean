/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Affine
import QPainleve.AlgebraicGeometry.Modules.Point
import QPainleve.RingTheory.Spectrum.Prime.Rank
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-! # Bundle ranks over fields -/

public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {K : Type u} [Field K] {M : (Spec (.of K)).Modules}

/-- Over a field any linear coordinates on global sections can be used
to measure the bundle rank. No quasi-coherence assumption is needed on
the one-point scheme. -/
theorem isVectorBundleOfRank_iff_finrank_of_equiv
    {N : Type*} [AddCommGroup N] [Module K N] (e : moduleSpecΓFunctor.obj M ≃ₗ[K] N) (r : ℕ) :
    isVectorBundleOfRank (Spec (.of K)) r M ↔
      Module.Finite K N ∧ Module.finrank K N = r := by
  have := isQuasicoherent_of_subsingleton_spec (R := .of K) M
  rw [isVectorBundleOfRank_iff_of_moduleSpecΓEquiv e]
  exact Module.finite_projective_rankAtStalk_iff_finrank _

/-- A finite type module over a field point has a well-defined finite rank. -/
theorem exists_isVectorBundleOfRank_of_field (M : (Spec (.of K)).Modules) [M.IsFiniteType] :
    ∃ r : ℕ, isVectorBundleOfRank (Spec (.of K)) r M := by
  have := isQuasicoherent_of_subsingleton_spec (R := .of K) M
  exact ⟨_, (isVectorBundleOfRank_iff_finrank_of_equiv (LinearEquiv.refl K _) _).mpr
    ⟨M.finite_moduleSpecΓ, rfl⟩⟩

/-- An invertible sheaf over a field is exactly a sheaf with
one-dimensional global sections. -/
theorem isInvertible_iff_finrank_eq_one (M : (Spec (.of K)).Modules) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _ M ↔
      Module.finrank K (moduleSpecΓFunctor.obj M) = 1 := by
  rw [← isVectorBundleOfRank_one,
    isVectorBundleOfRank_iff_finrank_of_equiv (LinearEquiv.refl K _)]
  exact and_iff_right_of_imp Module.finite_of_finrank_eq_succ

end AlgebraicGeometry.Scheme.Modules
