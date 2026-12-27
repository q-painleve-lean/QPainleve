/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.IsoLocus
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.IdealSheaf.IsoLocus

/-!
# Pullback of Cartier divisors along isomorphisms near the support

A morphism that is an isomorphism over the support of an effective Cartier divisor
pulls it back to an effective Cartier divisor. This is the local form of Cartier
pullback used when comparing blowups under modifications away from their centers.
When the pullback avoids the divisor, the ideal inclusion canonically trivializes
the pulled-back line bundle.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- Pullback preserves an effective Cartier divisor when the morphism is an isomorphism
over its support. -/
theorem IsEffectiveCartier.comap_of_support_subset_isoLocus {X Y : Scheme.{u}}
    {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier) (f : X ⟶ Y)
    (h : (I.support : Set Y) ⊆ f.isoLocus) :
    (I.comap f).IsEffectiveCartier :=
  (isEffectiveCartier_comap_iff_of_support_subset_isoLocus f h).mpr hI

/-- A morphism which is an isomorphism over the support preserves and
reflects the relative effective Cartier property. -/
theorem isRelativeEffectiveCartier_comap_iff_of_support_subset_isoLocus
    {X Y S : Scheme.{u}} {I : X.IdealSheafData} (f : X ⟶ S)
    (g : Y ⟶ X) (h : (I.support : Set X) ⊆ g.isoLocus) :
    (I.comap g).IsRelativeEffectiveCartier (g ≫ f) ↔ I.IsRelativeEffectiveCartier f := by
  have := I.isIso_subschemeMap_comap_of_support_subset_isoLocus g h
  rw [isRelativeEffectiveCartier_iff, isRelativeEffectiveCartier_iff,
    isEffectiveCartier_comap_iff_of_support_subset_isoLocus g h,
    (I.isPullback_comap_subschemeι g).w_assoc, MorphismProperty.cancel_left_of_respectsIso @Flat]

/-- An effective Cartier divisor away from the inverse image of the centre
has class pulled back from its scheme-theoretic image. -/
theorem IsEffectiveCartier.inv_mk_toInvertibleSheaf_mem_range_pullback_of_disjoint_centre
    {X Y : Scheme.{u}} {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (f : X ⟶ Y)
    [UniversallyClosed f] (hd : Disjoint (I.support : Set X) (f ⁻¹' f.centre)) :
    (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ∈ Set.range (LineBundleClass.pullback f) := by
  have he := I.comap_map_of_disjoint_centre f hd
  have hs : ((I.map f).support : Set Y) ⊆ f.isoLocus := by
    rw [← f.compl_centre, Set.subset_compl_iff_disjoint_right]
    exact I.disjoint_support_map_centre f hd
  have hj : ((I.map f).comap f).IsEffectiveCartier := by rwa [he]
  have hc := (isEffectiveCartier_comap_iff_of_support_subset_isoLocus f hs).mp hj
  refine ⟨(LineBundleClass.mk hc.toInvertibleSheaf)⁻¹, ?_⟩
  rw [LineBundleClass.pullback_inv, hc.pullback_mk_toInvertibleSheaf hj,
    LineBundleClass.mk_toInvertibleSheaf_congr _ hI he]

/-- The ideal class of an effective Cartier divisor pulls back to the trivial class
along a morphism whose image avoids its support. -/
theorem IsEffectiveCartier.pullback_mk_toInvertibleSheaf_eq_one_of_comap_eq_top
    {X Y : Scheme.{u}} {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier) {f : X ⟶ Y}
    (hf : I.comap f = ⊤) :
    LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf) = 1 := by
  rw [hI.pullback_mk_toInvertibleSheaf (hf.symm ▸ isEffectiveCartier_top X),
    LineBundleClass.mk_toInvertibleSheaf_congr _ (isEffectiveCartier_top X) hf,
    LineBundleClass.mk_toInvertibleSheaf_top]

/-- The divisor class of an effective Cartier divisor restricts to the trivial class on
the closed subscheme defined by an ideal with disjoint support. -/
theorem IsEffectiveCartier.pullback_effectiveCartierClass_eq_one_of_disjoint
    {X : Scheme.{u}} {I J : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (h : Disjoint (J.support : Set X) (I.support : Set X)) :
    LineBundleClass.pullback J.subschemeι (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 1 := by
  have hcomap : I.comap J.subschemeι = ⊤ := by
    apply (I.comap_eq_top_iff _).mpr
    ext x
    simpa using Set.disjoint_left.mp h (J.range_subschemeι.le (Set.mem_range_self x))
  rw [LineBundleClass.pullback_inv, hI.pullback_mk_toInvertibleSheaf_eq_one_of_comap_eq_top hcomap,
    inv_one]

namespace IsEffectiveCartier

open Scheme.Modules

variable {X Y : Scheme.{u}} {I : Y.IdealSheafData}

/-- The inclusion of an effective Cartier ideal trivializes its pullback to a
scheme disjoint from the divisor. -/
noncomputable def pullbackTrivializationOfComapEqTop (hI : I.IsEffectiveCartier) (f : X ⟶ Y)
    (hf : I.comap f = ⊤) :
    (pullback f).obj I.sheaf ≅ 𝟙_ X.Modules := by
  haveI := I.isIso_pullbackSheafHom f hI (hf.symm ▸ isEffectiveCartier_top X)
  haveI : IsIso (I.comap f).sheafι := by rw [hf]; infer_instance
  exact asIso (I.pullbackSheafHom f ≫ (I.comap f).sheafι)

/-- The trivialization is the pulled-back ideal inclusion. -/
@[simp]
theorem pullbackTrivializationOfComapEqTop_hom (hI : I.IsEffectiveCartier) (f : X ⟶ Y)
    (hf : I.comap f = ⊤) :
    (hI.pullbackTrivializationOfComapEqTop f hf).hom =
      (pullback f).map I.sheafι ≫ (pullbackObjUnitIso f).hom :=
  I.pullbackSheafHom_sheafι f

end IsEffectiveCartier

end AlgebraicGeometry.Scheme.IdealSheafData
