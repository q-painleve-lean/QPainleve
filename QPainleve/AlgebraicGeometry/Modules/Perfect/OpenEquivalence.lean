/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Away
public import QPainleve.AlgebraicGeometry.Modules.Perfect.ExtensionByZero

/-! # Perfect complexes on the open with closed support in the ambient scheme -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

open CategoryTheory.ObjectProperty

variable (U : X.Opens) [HasDerivedCategory.{w'} U.toScheme.Modules]

/-- Perfect complexes on U with support closed in the ambient X. -/
def perfectWithClosedSupport : ObjectProperty (DerivedCategory U.toScheme.Modules) :=
  fun K ↦ isPerfect U K ∧ IsClosed (U.ι '' cohomologySupport K)

@[simp] theorem perfectWithClosedSupport_iff (K : DerivedCategory U.toScheme.Modules) :
    perfectWithClosedSupport U K ↔ isPerfect U K ∧ IsClosed (U.ι '' cohomologySupport K) :=
  Iff.rfl

variable [HasDerivedCategory.{w} X.Modules]

/-- Extend across the missing boundary by zero. -/
@[expose] def perfectExtendByZero :
    (perfectWithClosedSupport U).FullSubcategory ⥤
      (perfectAway (U : Set X)ᶜ).FullSubcategory :=
  (perfectAway (U : Set X)ᶜ).lift ((perfectWithClosedSupport U).ι ⋙ derivedExtendByZero U)
    fun K ↦ (perfectAway_iff _ _).mpr ⟨(isPerfect_derivedExtendByZero_iff U K.obj).mpr
      ((perfectWithClosedSupport_iff _ _).mp K.property),
      disjoint_compl_left.mono_right (cohomologySupport_derivedExtendByZero_subset U K.obj)⟩

/-- Restrict to the interior. -/
@[expose] def perfectRestrict :
    (perfectAway (U : Set X)ᶜ).FullSubcategory ⥤
      (perfectWithClosedSupport U).FullSubcategory :=
  (perfectWithClosedSupport U).lift ((perfectAway (U : Set X)ᶜ).ι ⋙ U.ι.derivedRestrict)
    fun K ↦ by
      obtain ⟨hk, hd⟩ := (perfectAway_iff _ _).mp K.property
      refine (perfectWithClosedSupport_iff _ _).mpr ⟨isPerfect_derivedRestrict U.ι hk, ?_⟩
      change IsClosed (U.ι '' cohomologySupport (U.ι.derivedRestrict.obj K.obj))
      rw [cohomologySupport_derivedRestrict, Set.image_preimage_eq_inter_range, U.range_ι,
        Set.inter_eq_self_of_subset_left (Set.disjoint_compl_left_iff_subset.mp hd)]
      exact isClosed_cohomologySupport hk

@[simp] theorem perfectExtendByZero_obj_obj (K : (perfectWithClosedSupport U).FullSubcategory) :
    ((perfectExtendByZero U).obj K).obj = (derivedExtendByZero U).obj K.obj := by rfl

@[simp] theorem perfectExtendByZero_map_hom
    {K L : (perfectWithClosedSupport U).FullSubcategory} (f : K ⟶ L) :
    ((perfectExtendByZero U).map f).hom = (derivedExtendByZero U).map f.hom := by rfl

@[simp] theorem perfectRestrict_obj_obj (K : (perfectAway (U : Set X)ᶜ).FullSubcategory) :
    ((perfectRestrict U).obj K).obj = U.ι.derivedRestrict.obj K.obj := by rfl

@[simp] theorem perfectRestrict_map_hom
    {K L : (perfectAway (U : Set X)ᶜ).FullSubcategory} (f : K ⟶ L) :
    ((perfectRestrict U).map f).hom = U.ι.derivedRestrict.map f.hom := by rfl

/-- Adjunction induced by extension by zero and restriction on the two full subcategories. -/
def perfectExtendByZeroAdjunction : perfectExtendByZero U ⊣ perfectRestrict U :=
  (derivedExtendByZeroAdjunction U).restrictFullyFaithful
    (perfectWithClosedSupport U).fullyFaithfulι (perfectAway (U : Set X)ᶜ).fullyFaithfulι
      (Iso.refl _) (Iso.refl _)

@[simp] theorem perfectExtendByZeroAdjunction_unit_app_hom
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    ((perfectExtendByZeroAdjunction U).unit.app K).hom =
      (derivedExtendByZeroAdjunction U).unit.app K.obj := by
  change (perfectWithClosedSupport U).ι.map ((perfectExtendByZeroAdjunction U).unit.app K) = _
  erw [perfectExtendByZeroAdjunction, Adjunction.map_restrictFullyFaithful_unit_app]
  simp only [Functor.id_obj, ι_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

@[simp] theorem perfectExtendByZeroAdjunction_counit_app_hom
    (K : (perfectAway (U : Set X)ᶜ).FullSubcategory) :
    ((perfectExtendByZeroAdjunction U).counit.app K).hom =
      (derivedExtendByZeroAdjunction U).counit.app K.obj := by
  change (perfectAway (U : Set X)ᶜ).ι.map ((perfectExtendByZeroAdjunction U).counit.app K) = _
  erw [perfectExtendByZeroAdjunction, Adjunction.map_restrictFullyFaithful_counit_app]
  simp only [Functor.comp_obj, ι_obj, Functor.id_obj, Iso.refl_inv, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

instance (K : (perfectWithClosedSupport U).FullSubcategory) :
    IsIso ((perfectExtendByZeroAdjunction U).unit.app K) := by
  rw [← isIso_hom_iff, perfectExtendByZeroAdjunction_unit_app_hom]
  exact inferInstanceAs (IsIso ((derivedExtendByZeroAdjunction U).unit.app K.obj))

instance (K : (perfectAway (U : Set X)ᶜ).FullSubcategory) :
    IsIso ((perfectExtendByZeroAdjunction U).counit.app K) := by
  rw [← isIso_hom_iff, perfectExtendByZeroAdjunction_counit_app_hom]
  apply (isIso_derivedExtendByZeroAdjunction_counit_app_iff U K.obj).mpr
  exact Set.disjoint_compl_left_iff_subset.mp ((perfectAway_iff _ _).mp K.property).2

/-- Perfect complexes with closed support in X can be computed on the open. -/
@[expose] def perfectExtendByZeroEquivalence :
    (perfectWithClosedSupport U).FullSubcategory ≌ (perfectAway (U : Set X)ᶜ).FullSubcategory :=
  (perfectExtendByZeroAdjunction U).toEquivalence

@[simp] theorem perfectExtendByZeroEquivalence_functor :
    (perfectExtendByZeroEquivalence U).functor = perfectExtendByZero U := by rfl

@[simp] theorem perfectExtendByZeroEquivalence_inverse :
    (perfectExtendByZeroEquivalence U).inverse = perfectRestrict U := by rfl

end AlgebraicGeometry.Scheme.Modules
