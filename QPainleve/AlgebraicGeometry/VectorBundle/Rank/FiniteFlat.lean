/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.GeometricFiber
public import QPainleve.AlgebraicGeometry.Modules.Flat.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.RingTheory.Spectrum.Prime.Rank.Projective
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-! # Finite flat modules of constant geometric rank -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent]

variable [M.IsFiniteType]

/-- A finite type quasi-coherent flat module whose geometric fibres are
vector bundles of the same rank is a vector bundle of that rank. This
criterion needs no finite presentation assumption. -/
theorem exists_fixedRank_of_flat_of_geometric (hf : M.IsFlatOver (𝟙 X)) {r : ℕ}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ X),
      ∃ E : FiniteLocallyFreeSheaf.FixedRank (Spec (.of K)) r,
        Nonempty (E.obj.obj ≅ (pullback g).obj M)) :
    ∃ E : FiniteLocallyFreeSheaf.FixedRank X r, Nonempty (E.obj.obj ≅ M) := by
  have hr (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U.val)) :
      Module.rankAtStalk Γ(M, U.val) p = r := by
    have := hf.flat_sections_id U.property
    have := M.finite_sections_of_isAffineOpen _ U.property
    exact M.rankAtStalk_sections_of_geometric h U.property p
  have hfree : isFiniteLocallyFree X M := by
    refine M.isFiniteLocallyFree_of_finite_projective_sections _ (fun U ↦ U.property)
      (iSup_affineOpens_eq_top X) fun U ↦ ?_
    have := hf.flat_sections_id U.property
    have := M.finite_sections_of_isAffineOpen _ U.property
    refine ⟨this, (Module.projective_iff_isLocallyConstant_rankAtStalk _ _).mpr ?_⟩
    rw [funext (hr U)]
    exact IsLocallyConstant.const r
  let E : FiniteLocallyFreeSheaf X := ⟨M, hfree⟩
  have he : ∀ x, E.rank x = r :=
    (E.forall_rankAtStalk_sections_iff (P := (· = r))).mp hr
  exact ⟨⟨E, (E.isConstantRank_iff r).mpr he⟩, ⟨Iso.refl _⟩⟩

end AlgebraicGeometry.Scheme.Modules
