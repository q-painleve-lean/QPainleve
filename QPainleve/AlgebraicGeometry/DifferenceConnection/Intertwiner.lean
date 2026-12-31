/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.CategoryTheory.Inserter.Preadditive
public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Intertwiner
import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Degree

/-! # Rigidity of regular maps of rational difference connections -/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {E F : RationalDifferenceConnection σ}

/-- A regular horizontal morphism intertwines the semilinear operators
on the two generic fibers. -/
theorem semiconj_frobenius (f : E ⟶ F) :
    Function.Semiconj ((genericFiber X).map f.hom.hom).hom
      E.toFrobeniusModule.obj.frobenius F.toFrobeniusModule.obj.frobenius := by
  rw [← toWithRationalHom_map_fiberMap, WithRationalHom.fiberMap_hom]
  exact FrobeniusModuleCat.map_frobenius ((toWithRationalHom σ).map f).hom.hom

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1)

/-- The invariant-subspace condition for the degree-one stability test.
It constrains the degrees of the saturated subbundles on the original
curve, allowing proper nonzero invariant subspaces in the generic fiber. -/
def HasNonpositiveInvariantDegrees (E : RationalDifferenceConnection σ) : Prop :=
  ∀ W : Submodule X.functionField ((genericFiber X).obj E.bundle).obj,
    Set.MapsTo E.toFrobeniusModule.obj.frobenius W W → W ≠ ⊥ → W ≠ ⊤ →
      degree k (E.bundle.saturatedSubbundle W hX) ≤ 0

omit [IsProper (X ↘ Spec (.of k))] in
/-- Test the degree bound on each nonzero proper Frobenius-invariant subspace. -/
theorem hasNonpositiveInvariantDegrees_iff (E : RationalDifferenceConnection σ) :
    E.HasNonpositiveInvariantDegrees k hX ↔
      ∀ W : Submodule X.functionField ((genericFiber X).obj E.bundle).obj,
        Set.MapsTo E.toFrobeniusModule.obj.frobenius W W → W ≠ ⊥ → W ≠ ⊤ →
          degree k (E.bundle.saturatedSubbundle W hX) ≤ 0 := by
  rfl

/-- If the source has positive degree, the target has no larger degree,
and both satisfy the invariant-subspace test, then any nonzero regular
horizontal map along which the rank does not decrease is an isomorphism. -/
theorem isIso_of_hasNonpositiveInvariantDegrees
    (hE : E.HasNonpositiveInvariantDegrees k hX)
    (hF : F.HasNonpositiveInvariantDegrees k hX)
    (hr : E.bundle.rank (genericPoint X) ≤ F.bundle.rank (genericPoint X))
    (hd : 0 < degree k E.bundle) (hle : degree k F.bundle ≤ degree k E.bundle)
    (f : E ⟶ F) (hf : f ≠ 0) : IsIso f := by
  rw [← isIso_iff_of_reflects_iso f (forgetBundle σ), forgetBundle_map]
  refine isIso_of_semiconj_of_degree_bounds hX k (semiconj_frobenius f) (map_zero _)
    (a := 0) ?_ hF (by simpa using hd) (mt (forgetBundle σ).map_eq_zero_iff.mp hf) hr hle
  intro W hw ht
  by_cases hz : W = ⊥
  · rw [hz, degree_saturatedSubbundle_bot]
  exact hE W hw hz ht

local notation "U" => forgetBundle σ ⋙ ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)

/-- A nonzero underlying regular map of connections satisfying the degree
bounds is an isomorphism of sheaves. -/
theorem isIso_map_of_ne_zero
    (hE : E.HasNonpositiveInvariantDegrees k hX)
    (hF : F.HasNonpositiveInvariantDegrees k hX)
    (hr : E.bundle.rank (genericPoint X) ≤ F.bundle.rank (genericPoint X))
    (hd : 0 < degree k E.bundle) (hle : degree k F.bundle ≤ degree k E.bundle)
    (g : E ⟶ F) (hg : (U).map g ≠ 0) :
    IsIso ((U).map g) := by
  have := isIso_of_hasNonpositiveInvariantDegrees k hX hE hF hr hd hle g
    (mt (U).map_eq_zero_iff.mpr hg)
  exact (U).map_isIso g

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
