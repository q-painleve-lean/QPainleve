/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.ClosedImmersion
import TauCeti.CategoryTheory.Subobject.FactorThru
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! # Base change for recovery from a closed subscheme -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

/-- Ideal multiples pull back by image without any flatness condition. -/
theorem AlgebraicGeometry.Scheme.IdealSheafData.pulled_imageSubobject_tensorSheafι
    {X X' : Scheme.{u}} (I : X.IdealSheafData) (p : X' ⟶ X) (M : X.Modules) :
    pulled p (imageSubobject (I.tensorSheafι M)) =
      imageSubobject ((I.comap p).tensorSheafι ((pullback p).obj M)) := by
  rw [pulled_imageSubobject,
    ← imageSubobject_comp_eq_of_epi (Functor.LaxMonoidal.μ (pullback p) M I.sheaf),
    I.μ_pullback_map_tensorSheafι, imageSubobject_comp_eq_of_epi]

namespace CategoryTheory.IsPullback

variable {X Y X' Y' : Scheme.{u}} {j : Y ⟶ X} {j' : Y' ⟶ X'} {q : Y' ⟶ Y} {p : X' ⟶ X}
    (H : IsPullback q j' j p) [IsClosedImmersion j] {M : X.Modules}

local notation "η" => Adjunction.unit (pullbackPushforwardAdjunction j)
local notation "η'" => Adjunction.unit (pullbackPushforwardAdjunction j')

include H in
/-- The kernel of restriction pulls back by image across an arbitrary
cartesian square. -/
theorem pulled_kernelSubobject_unit (M : X.Modules) :
    pulled p (kernelSubobject ((η).app M)) =
      kernelSubobject ((η').app ((pullback p).obj M)) := by
  have : IsClosedImmersion j' := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) H inferInstance
  rw [j.kernelSubobject_unit_eq_imageSubobject_tensorSheafι,
    j'.kernelSubobject_unit_eq_imageSubobject_tensorSheafι,
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback j H.flip]
  exact j.ker.pulled_imageSubobject_tensorSheafι p M

include H in
/-- Lower bounds by the kernel survive arbitrary changes of base, including
those for which pullback is not left exact. -/
theorem kernelSubobject_unit_le_pulled
    {U : Subobject M} (hU : kernelSubobject ((η).app M) ≤ U) :
    kernelSubobject ((η').app ((pullback p).obj M)) ≤ pulled p U := by
  rw [← pulled_kernelSubobject_unit H]
  exact pulled_mono p hU

include H in
/-- After changing the base, compare subobjects on the resulting closed scheme
by pulling back their original restrictions. Only the target needs a lower bound. -/
theorem pulled_le_pulled_iff_on_closed_subscheme
    (U V : Subobject M) (hV : kernelSubobject ((η).app M) ≤ V) :
    pulled p U ≤ pulled p V ↔ pulled q (pulled j U) ≤ pulled q (pulled j V) := by
  have : IsClosedImmersion j' := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) H inferInstance
  rw [← j'.pulled_le_pulled_iff_of_kernelSubobject_le _ _ (kernelSubobject_unit_le_pulled H hV),
    ← pulled_commSq U H.toCommSq, ← pulled_commSq V H.toCommSq, OrderIso.le_iff_le]

/-- Test the action of a map defined only after changing base. Here `b` represents
its restriction in the canonical comparison isomorphisms. -/
theorem pulled_factors_iff_on_closed_subscheme {N : X.Modules}
    (U : Subobject M) (V : Subobject N)
    (hV : kernelSubobject ((η).app N) ≤ V)
    (a : (pullback p).obj M ⟶ (pullback p).obj N)
    (b : (pullback q).obj ((pullback j).obj M) ⟶ (pullback q).obj ((pullback j).obj N))
    (h : (pullback j').map a ≫ (pullbackCompIsoOfCommSq H.flip.toCommSq).hom.app N =
      (pullbackCompIsoOfCommSq H.flip.toCommSq).hom.app M ≫ b) :
    (pulled p V).Factors ((pulled p U).arrow ≫ a) ↔
      (pulled q (pulled j V)).Factors ((pulled q (pulled j U)).arrow ≫ b) := by
  have : IsClosedImmersion j' := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) H inferInstance
  rw [← j'.pulled_factors_iff_of_kernelSubobject_le _ _ _ (H.kernelSubobject_unit_le_pulled hV),
    ← pulled_commSq U H.flip.toCommSq, ← pulled_commSq V H.flip.toCommSq]
  let e := pullbackCompIsoOfCommSq H.flip.toCommSq
  let W := pulled j' (pulled p U)
  rw [Subobject.factors_mapIsoToOrderIso_iff,
    ← Subobject.factors_comp_iff_of_isSplitEpi (pulled j' (pulled p V))
      (Subobject.mapIsoToOrderIsoObjIso (e.app M) W).hom,
    Category.assoc, Subobject.mapIsoToOrderIsoObjIso_hom_arrow_assoc]
  have hw : (e.app M).hom ≫ b = (pullback j').map a ≫ (e.app N).hom := h.symm
  rw [← Category.assoc (e.app M).hom, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Extending a subobject from a closed subscheme by taking the preimage
commutes with arbitrary base change. -/
theorem pulled_pulledOrderIso_symm [IsClosedImmersion j']
    (V : Subobject ((pullback j).obj M)) :
    pulled p ((j.pulledOrderIso M).symm V).val =
      ((j'.pulledOrderIso _).symm
        (Subobject.mapIsoToOrderIso ((pullbackCompIsoOfCommSq H.toCommSq).app M)
          (pulled q V))).val := by
  let U := (j.pulledOrderIso M).symm V
  let W : Set.Ici (kernelSubobject ((η').app ((pullback p).obj M))) :=
    ⟨pulled p U.val, kernelSubobject_unit_le_pulled H U.property⟩
  apply congrArg Subtype.val (a₁ := W)
  apply (j'.pulledOrderIso _).injective
  rw [OrderIso.apply_symm_apply, Scheme.Hom.pulledOrderIso_apply]
  exact (pulled_commSq U.val H.toCommSq).symm.trans (by
    rw [show pulled j U.val = V from j.pulled_pulledOrderIso_symm_val V]
    rfl)

end CategoryTheory.IsPullback
