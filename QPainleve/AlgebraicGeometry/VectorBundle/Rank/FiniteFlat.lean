/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.GeometricFiber
public import TauCeti.AlgebraicGeometry.ResidueField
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

/-- A finite type quasi-coherent flat module has rank r if each point lies
in the image of some morphism on which its pullback is a vector bundle of
rank r. The testing schemes may vary with the point. -/
theorem isVectorBundleOfRank_of_flat_of_exists_pullback (hf : M.IsFlatOver (𝟙 X)) {r : ℕ}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (g : Y ⟶ X), x ∈ Set.range g ∧
      isVectorBundleOfRank Y r ((pullback g).obj M)) :
    isVectorBundleOfRank X r M := by
  have hr (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U.val)) :
      Module.rankAtStalk Γ(M, U.val) p = r := by
    have := hf.flat_sections_id U.property
    have := M.finite_sections_of_isAffineOpen _ U.property
    obtain ⟨Y, g, ⟨y, hy⟩, hg⟩ := h (U.property.fromSpec p)
    exact M.rankAtStalk_sections_of_isVectorBundleOfRank_pullback g U.property p y hy hg
  have hfree : isFiniteLocallyFree X M := by
    refine M.isFiniteLocallyFree_iff_forall_isAffineOpen.mpr fun U hU ↦ ?_
    have := hf.flat_sections_id hU
    have := M.finite_sections_of_isAffineOpen _ hU
    refine ⟨this, (Module.projective_iff_isLocallyConstant_rankAtStalk _ _).mpr ?_⟩
    rw [funext (hr ⟨U, hU⟩)]
    exact IsLocallyConstant.const r
  let E : FiniteLocallyFreeSheaf X := ⟨M, hfree⟩
  have he : ∀ x, E.rank x = r :=
    (E.forall_rankAtStalk_sections_iff (P := (· = r))).mp hr
  exact isVectorBundleOfRank_iff.mpr ⟨hfree, (E.isConstantRank_iff r).mpr he⟩

/-- A finite type quasi-coherent flat module whose geometric fibres are
vector bundles of the same rank is a vector bundle of that rank. This
criterion needs no finite presentation assumption. -/
theorem isVectorBundleOfRank_of_flat_of_geometric (hf : M.IsFlatOver (𝟙 X)) {r : ℕ}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ X),
      isVectorBundleOfRank (Spec (.of K)) r ((pullback g).obj M)) :
    isVectorBundleOfRank X r M := by
  apply isVectorBundleOfRank_of_flat_of_exists_pullback hf
  intro x
  exact ⟨_, X.fromSpecAlgebraicClosure x, by rw [X.range_fromSpecAlgebraicClosure]; rfl, h _ _⟩

end AlgebraicGeometry.Scheme.Modules
