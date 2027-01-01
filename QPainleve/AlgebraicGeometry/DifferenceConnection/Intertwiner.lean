/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Frobenius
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

omit [IsProper (X ↘ Spec (.of k))] in
private theorem of_mono_of_degree_le (hF : F.HasNonpositiveInvariantDegrees k hX)
    (f : E ⟶ F) [Mono f.hom.hom.hom]
    (hd : ∀ W, degree k (E.bundle.saturatedSubbundle W hX) ≤
      degree k (F.bundle.saturatedSubbundle (W.map ((genericFiber X).map f.hom.hom).hom.hom) hX)) :
    E.HasNonpositiveInvariantDegrees k hX := by
  rw [hasNonpositiveInvariantDegrees_iff] at hF ⊢
  intro W hW hbot htop
  let g := ((genericFiber X).map f.hom.hom).hom.hom
  have hi : Function.Injective g := genericFiber_map_injective f.hom.hom
  refine (hd W).trans (hF _ ?_ ?_ ?_)
  · exact (semiconj_frobenius f).mapsTo_image hW
  · intro h
    apply hbot
    exact Submodule.map_injective_of_injective hi (h.trans (Submodule.map_bot _).symm)
  · intro h
    apply htop
    rw [← Submodule.comap_map_eq_of_injective hi W, h, Submodule.comap_top]

/-- The degree bound passes to a connection embedded by a regular horizontal map.
The saturated image of a proper invariant subspace is still proper. -/
theorem HasNonpositiveInvariantDegrees.of_mono
    (hF : F.HasNonpositiveInvariantDegrees k hX)
    (f : E ⟶ F) [Mono f.hom.hom.hom] : E.HasNonpositiveInvariantDegrees k hX := by
  exact of_mono_of_degree_le k hX hF f fun W ↦
    degree_saturatedSubbundle_le_degree_saturatedSubbundle_map hX f.hom.hom (W := W) k

omit [IsProper (X ↘ Spec (.of k))] in
/-- A horizontal isomorphism preserves the invariant degree bound. -/
theorem hasNonpositiveInvariantDegrees_iff_of_iso (i : E ≅ F) :
    E.HasNonpositiveInvariantDegrees k hX ↔ F.HasNonpositiveInvariantDegrees k hX := by
  suffices ∀ {E F : RationalDifferenceConnection σ}, (E ≅ F) →
      F.HasNonpositiveInvariantDegrees k hX → E.HasNonpositiveInvariantDegrees k hX from
    ⟨this i.symm, this i⟩
  intro E F i hF
  have : IsIso i.hom.hom.hom.hom := inferInstanceAs (IsIso
    (((forgetBundle σ) ⋙ (Scheme.Modules.isFiniteLocallyFree X).ι).map i.hom))
  refine of_mono_of_degree_le k hX hF i.hom fun W ↦ ?_
  have hw := (Submodule.comap_map_eq_of_injective (genericFiber_map_injective i.hom.hom.hom) W).symm
  have := (isPullback_saturatedSubbundleMap hX i.hom.hom.hom hw).isIso_fst_of_isIso
  exact (degree_congr k (asIso (saturatedSubbundleMap hX i.hom.hom.hom hw.le).hom)).le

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
