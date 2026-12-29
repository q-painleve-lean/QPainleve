/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Annihilator.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic

/-!
# Comparing scheme-theoretic supports

The annihilator after pullback may be larger than the extended ideal.
The comparison goes from the recomputed support to the base change
of the original one. Its underlying map is a universal homeomorphism.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (p : Y ⟶ X)

local notation "finM" => (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)
local notation "finN" =>
  (fun V ↦ finite_sections_of_isAffineOpen (Functor.obj (pullback p) M) V.val V.property)

open IdealSheafData TauCeti.AlgebraicGeometry

section Comparison

local notation "I" => IdealSheafData.comap (annihilator M finM) p
local notation "J" => annihilator (Functor.obj (pullback p) M) finN

instance : IsThickening (inclusion (comap_annihilator_le M p)) := by
  refine { toIsClosedImmersion := inferInstance, surj := ?_ }
  have hr : Set.range (J).subschemeι = Set.range (I).subschemeι := by
    rw [range_subschemeι_annihilator, stalkSupport_pullback, range_subschemeι,
      support_comap, ← M.range_subschemeι_annihilator finM, range_subschemeι]
    rfl
  rw [← Set.range_eq_univ]
  apply (Set.image_eq_image (I).subschemeι.injective).mp
  rw [Set.image_univ, ← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
    inclusion_subschemeι, hr]

end Comparison

section BaseChange

variable {S T : Scheme.{u}} (f : X ⟶ S) {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

include H

/-- When the annihilator pulls back exactly, so does the defining ideal
of the closed immersion of the support into the base. -/
theorem ker_support_baseChange_of_annihilator_eq
    [IsClosedImmersion ((M.annihilator finM).subschemeι ≫ f)]
    (he : (((pullback p).obj M).annihilator finN) = ((M.annihilator finM).comap p)) :
    ((((pullback p).obj M).annihilator finN).subschemeι ≫ q).ker =
      ((M.annihilator finM).subschemeι ≫ f).ker.comap g :=
  IdealSheafData.ker_eq_comap_of_isPullback _
    (IdealSheafData.isPullback_subschemeMap_of_eq he H).flip

/-- For a closed support over the base, exact pullback of the annihilator
reduces the isomorphism test to vanishing of the defining ideal on the test scheme. -/
theorem isIso_support_baseChange_iff_of_annihilator_eq
    [IsClosedImmersion ((M.annihilator finM).subschemeι ≫ f)]
    (he : (((pullback p).obj M).annihilator finN) = ((M.annihilator finM).comap p)) :
    IsIso ((((pullback p).obj M).annihilator finN).subschemeι ≫ q) ↔
      ((M.annihilator finM).subschemeι ≫ f).ker ≤ g.ker := by
  have hp := IdealSheafData.isPullback_subschemeMap_of_eq he H
  have : IsClosedImmersion ((((pullback p).obj M).annihilator finN).subschemeι ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hp inferInstance
  rw [IsClosedImmersion.isIso_iff_ker_eq_bot,
    ker_support_baseChange_of_annihilator_eq M p f H he,
    IdealSheafData.le_ker_iff_comap_eq_bot]

end BaseChange

end AlgebraicGeometry.Scheme.Modules
