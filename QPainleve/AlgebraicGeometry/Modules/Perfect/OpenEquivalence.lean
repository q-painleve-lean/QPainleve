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

/-- Closed ambient support is exactly the additional condition for
extension by zero of a perfect complex to be perfect. -/
theorem perfectWithClosedSupport_eq_inverseImage [HasDerivedCategory.{w} X.Modules] :
    perfectWithClosedSupport U = (isPerfect X).inverseImage (derivedExtendByZero U) := by
  ext K
  exact (isPerfect_derivedExtendByZero_iff U K).symm

instance : (perfectWithClosedSupport U).IsTriangulated := by
  let := HasDerivedCategory.standard X.Modules
  rw [perfectWithClosedSupport_eq_inverseImage]
  infer_instance

instance : (perfectWithClosedSupport U).IsStableUnderRetracts := by
  let := HasDerivedCategory.standard X.Modules
  rw [perfectWithClosedSupport_eq_inverseImage]
  infer_instance

variable [HasDerivedCategory.{w} X.Modules]

/-- Extend across the missing boundary by zero. -/
def perfectExtendByZero :
    (perfectWithClosedSupport U).FullSubcategory ⥤
      (perfectAway (U : Set X)ᶜ).FullSubcategory :=
  (perfectAway (U : Set X)ᶜ).lift ((perfectWithClosedSupport U).ι ⋙ derivedExtendByZero U)
    fun K ↦ (perfectAway_iff _ _).mpr ⟨(isPerfect_derivedExtendByZero_iff U K.obj).mpr
      ((perfectWithClosedSupport_iff _ _).mp K.property),
      disjoint_compl_left.mono_right (cohomologySupport_derivedExtendByZero_subset U K.obj)⟩

/-- Restrict to the interior. -/
def perfectRestrict :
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

@[simp] theorem perfectExtendByZero_comp_ι :
    perfectExtendByZero U ⋙ (perfectAway (U : Set X)ᶜ).ι =
      (perfectWithClosedSupport U).ι ⋙ derivedExtendByZero U := by rfl

@[simp] theorem perfectRestrict_comp_ι :
    perfectRestrict U ⋙ (perfectWithClosedSupport U).ι =
      (perfectAway (U : Set X)ᶜ).ι ⋙ U.ι.derivedRestrict := by rfl

@[simp] theorem perfectExtendByZero_obj_obj (K : (perfectWithClosedSupport U).FullSubcategory) :
    ((perfectExtendByZero U).obj K).obj = (derivedExtendByZero U).obj K.obj := by rfl

@[simp] theorem perfectExtendByZero_map_hom
    {K L : (perfectWithClosedSupport U).FullSubcategory} (f : K ⟶ L) :
    ((perfectExtendByZero U).map f).hom =
      eqToHom (perfectExtendByZero_obj_obj U K) ≫ (derivedExtendByZero U).map f.hom ≫
        eqToHom (perfectExtendByZero_obj_obj U L).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq (perfectExtendByZero_comp_ι U) f
    (perfectExtendByZero_obj_obj U K) (perfectExtendByZero_obj_obj U L)

@[simp] theorem perfectRestrict_obj_obj (K : (perfectAway (U : Set X)ᶜ).FullSubcategory) :
    ((perfectRestrict U).obj K).obj = U.ι.derivedRestrict.obj K.obj := by rfl

@[simp] theorem perfectRestrict_map_hom
    {K L : (perfectAway (U : Set X)ᶜ).FullSubcategory} (f : K ⟶ L) :
    ((perfectRestrict U).map f).hom =
      eqToHom (perfectRestrict_obj_obj U K) ≫ U.ι.derivedRestrict.map f.hom ≫
        eqToHom (perfectRestrict_obj_obj U L).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq (perfectRestrict_comp_ι U) f
    (perfectRestrict_obj_obj U K) (perfectRestrict_obj_obj U L)

/-- Adjunction induced by extension by zero and restriction on the two full subcategories. -/
def perfectExtendByZeroAdjunction : perfectExtendByZero U ⊣ perfectRestrict U :=
  (derivedExtendByZeroAdjunction U).restrictFullyFaithful
    (perfectWithClosedSupport U).fullyFaithfulι (perfectAway (U : Set X)ᶜ).fullyFaithfulι
      (Iso.refl _) (Iso.refl _)

@[simp] theorem perfectExtendByZeroAdjunction_unit_app_hom
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    ((perfectExtendByZeroAdjunction U).unit.app K).hom =
      (derivedExtendByZeroAdjunction U).unit.app K.obj ≫ eqToHom (by simp) := by
  erw [eqToHom_refl, Category.comp_id]
  change (perfectWithClosedSupport U).ι.map ((perfectExtendByZeroAdjunction U).unit.app K) = _
  erw [perfectExtendByZeroAdjunction, Adjunction.map_restrictFullyFaithful_unit_app]
  simp only [Functor.id_obj, ι_obj, Functor.comp_obj, Iso.refl_hom, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

@[simp] theorem perfectExtendByZeroAdjunction_counit_app_hom
    (K : (perfectAway (U : Set X)ᶜ).FullSubcategory) :
    ((perfectExtendByZeroAdjunction U).counit.app K).hom =
      eqToHom (by simp) ≫ (derivedExtendByZeroAdjunction U).counit.app K.obj := by
  erw [eqToHom_refl, Category.id_comp]
  change (perfectAway (U : Set X)ᶜ).ι.map ((perfectExtendByZeroAdjunction U).counit.app K) = _
  erw [perfectExtendByZeroAdjunction, Adjunction.map_restrictFullyFaithful_counit_app]
  simp only [Functor.comp_obj, ι_obj, Functor.id_obj, Iso.refl_inv, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

instance (K : (perfectWithClosedSupport U).FullSubcategory) :
    IsIso ((perfectExtendByZeroAdjunction U).unit.app K) := by
  rw [← isIso_hom_iff, perfectExtendByZeroAdjunction_unit_app_hom]
  infer_instance

instance (K : (perfectAway (U : Set X)ᶜ).FullSubcategory) :
    IsIso ((perfectExtendByZeroAdjunction U).counit.app K) := by
  rw [← isIso_hom_iff, perfectExtendByZeroAdjunction_counit_app_hom]
  rw [isIso_comp_left_iff]
  apply (isIso_derivedExtendByZeroAdjunction_counit_app_iff U K.obj).mpr
  exact Set.disjoint_compl_left_iff_subset.mp ((perfectAway_iff _ _).mp K.property).2

/-- Perfect complexes with closed support in X can be computed on the open. -/
def perfectExtendByZeroEquivalence :
    (perfectWithClosedSupport U).FullSubcategory ≌ (perfectAway (U : Set X)ᶜ).FullSubcategory :=
  (perfectExtendByZeroAdjunction U).toEquivalence

@[simp] theorem perfectExtendByZeroEquivalence_functor :
    (perfectExtendByZeroEquivalence U).functor = perfectExtendByZero U := by rfl

@[simp] theorem perfectExtendByZeroEquivalence_inverse :
    (perfectExtendByZeroEquivalence U).inverse = perfectRestrict U := by rfl

instance : (perfectExtendByZero U).IsEquivalence := by
  rw [← perfectExtendByZeroEquivalence_functor]
  infer_instance

instance : (perfectRestrict U).IsEquivalence := by
  rw [← perfectExtendByZeroEquivalence_inverse]
  infer_instance

@[simp] theorem perfectExtendByZeroEquivalence_unitIso_hom_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (perfectExtendByZeroEquivalence U).unitIso.hom.app K =
      (perfectExtendByZeroAdjunction U).unit.app K ≫ eqToHom (by simp) := by
  erw [eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem perfectExtendByZeroEquivalence_counitIso_hom_app
    (K : (perfectAway (U : Set X)ᶜ).FullSubcategory) :
    (perfectExtendByZeroEquivalence U).counitIso.hom.app K =
      eqToHom (by simp) ≫ (perfectExtendByZeroAdjunction U).counit.app K := by
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem perfectExtendByZeroEquivalence_unitIso_inv_app
    (K : (perfectWithClosedSupport U).FullSubcategory) :
    (perfectExtendByZeroEquivalence U).unitIso.inv.app K =
      eqToHom (by simp) ≫ inv ((perfectExtendByZeroAdjunction U).unit.app K) := by
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem perfectExtendByZeroEquivalence_counitIso_inv_app
    (K : (perfectAway (U : Set X)ᶜ).FullSubcategory) :
    (perfectExtendByZeroEquivalence U).counitIso.inv.app K =
      inv ((perfectExtendByZeroAdjunction U).counit.app K) ≫ eqToHom (by simp) := by
  erw [eqToHom_refl, Category.comp_id]
  rfl

end AlgebraicGeometry.Scheme.Modules
