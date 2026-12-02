/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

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

/-- Inverse image of a packaged effective Cartier ideal along an open immersion. -/
noncomputable def comapEffectiveCartier {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (I : {J : Y.IdealSheafData // J.IsEffectiveCartier}) :
    {J : X.IdealSheafData // J.IsEffectiveCartier} :=
  ⟨I.val.comap f, I.property.comap f⟩

@[simp]
theorem comapEffectiveCartier_val {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (I : {J : Y.IdealSheafData // J.IsEffectiveCartier}) :
    (comapEffectiveCartier f I).val = I.val.comap f :=
  (rfl)

/-- Pullback preserves an effective Cartier divisor when the morphism is an isomorphism
over its support. -/
theorem IsEffectiveCartier.comap_of_support_subset_isoLocus {X Y : Scheme.{u}}
    {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier) (f : X ⟶ Y)
    (h : (I.support : Set Y) ⊆ f.isoLocus) :
    (I.comap f).IsEffectiveCartier := by
  apply isEffectiveCartier_of_forall_exists_isOpenImmersion
  intro x
  by_cases hx : f x ∈ I.support
  · let U := f.isoLocus
    let V := f ⁻¹ᵁ U
    have : IsIso (f ∣_ U) := inferInstanceAs (IsIso (f ∣_ f.isoLocus))
    refine ⟨_, V.ι, inferInstance, ⟨⟨x, h hx⟩, rfl⟩, ?_⟩
    rw [← comap_comp, ← morphismRestrict_ι, comap_comp]
    exact (hI.comap U.ι).comap (f ∣_ U)
  · let V := f ⁻¹ᵁ I.support.compl
    refine ⟨_, V.ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    rw [← comap_comp, (I.comap_eq_top_iff _).mpr ?_]
    · exact isEffectiveCartier_top _
    · rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]

/-- If a morphism is an isomorphism over the support of an ideal, its inverse image
is effective Cartier exactly when the original ideal is effective Cartier. -/
theorem isEffectiveCartier_comap_iff_of_support_subset_isoLocus {X Y : Scheme.{u}}
    {I : Y.IdealSheafData} (f : X ⟶ Y) (h : (I.support : Set Y) ⊆ f.isoLocus) :
    (I.comap f).IsEffectiveCartier ↔ I.IsEffectiveCartier := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ hI.comap_of_support_subset_isoLocus f h⟩
  apply isEffectiveCartier_of_forall_exists_isOpenImmersion
  intro y
  by_cases hy : y ∈ I.support
  · let U := f.isoLocus
    have : IsIso (f ∣_ U) := inferInstanceAs (IsIso (f ∣_ f.isoLocus))
    let g : U.toScheme ⟶ X := inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι
    have hg : g ≫ f = U.ι := by
      dsimp only [g]
      rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    refine ⟨_, U.ι, inferInstance, ⟨⟨y, h hy⟩, rfl⟩, ?_⟩
    rw [← hg, comap_comp]
    exact hI.comap g
  · let U : Y.Opens := I.support.compl
    refine ⟨_, U.ι, inferInstance, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
    rw [(I.comap_eq_top_iff _).mpr (Scheme.Opens.ι_preimage_self U)]
    exact isEffectiveCartier_top _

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
