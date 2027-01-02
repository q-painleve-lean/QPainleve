/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.BaseChange.ClosedImmersion
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Affine.Range

/-!
# Testing containment on the sections of a base-changed closed subscheme

The maps in the tests are obtained by restricting the original maps and then
changing the base. In particular there is no need to identify the sections of
a pulled back subobject, or to assume flatness of the change of base.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

namespace CategoryTheory.IsPullback

variable {X Y X' Y' : Scheme.{u}} {j : Y ⟶ X} {j' : Y' ⟶ X'} {q : Y' ⟶ Y} {p : X' ⟶ X}
    (H : IsPullback q j' j p) [IsClosedImmersion j] {M N : X.Modules}
    [((pullback q).obj ((pullback j).obj N)).IsQuasicoherent]

local notation "F" => pullback j ⋙ pullback q
local notation "η" => Adjunction.unit (pullbackPushforwardAdjunction j)

include H

/-- Compare two images after arbitrary base change by testing the ranges of the maps
on an affine cover of the base-changed closed subscheme. -/
theorem imageSubobject_map_le_iff_forall_range_appₗ_le {L : X.Modules}
    (f : M ⟶ N) (g : L ⟶ N)
    [((pullback q).obj ((pullback j).obj M)).IsQuasicoherent]
    [((pullback q).obj ((pullback j).obj L)).IsQuasicoherent]
    (hg : kernelSubobject ((η).app N) ≤ imageSubobject g)
    {ι : Type*} {W : ι → Y'.Opens} (hW : iSup W = ⊤) (ha : ∀ i, IsAffineOpen (W i)) :
    imageSubobject ((pullback p).map f) ≤ imageSubobject ((pullback p).map g) ↔
      ∀ i, LinearMap.range (((F).map f).appₗ (W i)) ≤
        LinearMap.range (((F).map g).appₗ (W i)) := by
  rw [← pulled_imageSubobject, ← pulled_imageSubobject,
    H.pulled_le_pulled_iff_on_closed_subscheme _ _ hg, pulled_imageSubobject,
    pulled_imageSubobject, pulled_imageSubobject, pulled_imageSubobject]
  exact Scheme.Modules.Hom.imageSubobject_le_iff_forall_range_appₗ_le _ _ hW ha

/-- On an affine closed test scheme compare the ranges on global sections. -/
theorem imageSubobject_map_le_iff_range_appₗ_top_le [IsAffine Y'] {L : X.Modules}
    (f : M ⟶ N) (g : L ⟶ N)
    [((pullback q).obj ((pullback j).obj M)).IsQuasicoherent]
    [((pullback q).obj ((pullback j).obj L)).IsQuasicoherent]
    (hg : kernelSubobject ((η).app N) ≤ imageSubobject g) :
    imageSubobject ((pullback p).map f) ≤ imageSubobject ((pullback p).map g) ↔
      LinearMap.range (((F).map f).appₗ ⊤) ≤ LinearMap.range (((F).map g).appₗ ⊤) := by
  simpa using H.imageSubobject_map_le_iff_forall_range_appₗ_le f g hg
    (W := fun _ : Unit ↦ ⊤) (by simp) (fun _ ↦ isAffineOpen_top Y')

/-- For maps defined over the test scheme itself, use the restriction `b` in the
pullback comparison isomorphisms. Only the original stage maps are pulled back.
In particular the test works for solutions that do not lift to the original base. -/
theorem pulled_factors_iff_forall_range_appₗ_le
    (U : Subobject M) (V : Subobject N)
    [((pullback q).obj ((pullback j).obj U)).IsQuasicoherent]
    [((pullback q).obj ((pullback j).obj V)).IsQuasicoherent]
    (hV : kernelSubobject ((η).app N) ≤ V)
    (a : (pullback p).obj M ⟶ (pullback p).obj N)
    (b : (pullback q).obj ((pullback j).obj M) ⟶ (pullback q).obj ((pullback j).obj N))
    (h : (pullback j').map a ≫ (pullbackCompIsoOfCommSq H.flip.toCommSq).hom.app N =
      (pullbackCompIsoOfCommSq H.flip.toCommSq).hom.app M ≫ b)
    {ι : Type*} {W : ι → Y'.Opens} (hW : iSup W = ⊤) (ha : ∀ i, IsAffineOpen (W i)) :
    (pulled p V).Factors ((pulled p U).arrow ≫ a) ↔
      ∀ i, LinearMap.range (((F).map U.arrow ≫ b).appₗ (W i)) ≤
        LinearMap.range (((F).map V.arrow).appₗ (W i)) := by
  rw [H.pulled_factors_iff_on_closed_subscheme U V hV a b h]
  refine Iff.trans ⟨Subobject.exists_le_of_factors, Subobject.factors_of_exists_le⟩ ?_
  rw [pulled_eq_imageSubobject j, pulled_eq_imageSubobject j,
    pulled_imageSubobject, pulled_imageSubobject, Subobject.exists_obj_imageSubobject]
  exact Scheme.Modules.Hom.imageSubobject_le_iff_forall_range_appₗ_le _ _ hW ha

/-- On an affine closed test scheme the factorization criterion reduces to global sections. -/
theorem pulled_factors_iff_range_appₗ_top_le [IsAffine Y']
    (U : Subobject M) (V : Subobject N)
    [((pullback q).obj ((pullback j).obj U)).IsQuasicoherent]
    [((pullback q).obj ((pullback j).obj V)).IsQuasicoherent]
    (hV : kernelSubobject ((η).app N) ≤ V)
    (a : (pullback p).obj M ⟶ (pullback p).obj N)
    (b : (pullback q).obj ((pullback j).obj M) ⟶ (pullback q).obj ((pullback j).obj N))
    (h : (pullback j').map a ≫ (pullbackCompIsoOfCommSq H.flip.toCommSq).hom.app N =
      (pullbackCompIsoOfCommSq H.flip.toCommSq).hom.app M ≫ b) :
    (pulled p V).Factors ((pulled p U).arrow ≫ a) ↔
      LinearMap.range (((F).map U.arrow ≫ b).appₗ ⊤) ≤
        LinearMap.range (((F).map V.arrow).appₗ ⊤) := by
  simpa using H.pulled_factors_iff_forall_range_appₗ_le U V hV a b h
    (W := fun _ : Unit ↦ ⊤) (by simp) (fun _ ↦ isAffineOpen_top Y')

end CategoryTheory.IsPullback
