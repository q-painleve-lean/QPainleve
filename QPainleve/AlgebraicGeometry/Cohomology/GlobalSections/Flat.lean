/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Scalars
public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Linear
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections

/-! # Derived extension of scalars on a flat scheme and derived global sections -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory DerivedCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    [Flat (X ↘ Spec (.of R))]

/-- On a flat scheme, extension of scalars is exact and acts termwise. -/
abbrev derivedPullbackTilde : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory X.Modules :=
  (pullbackTilde R X).mapDerivedCategory

/-- Derived extension of scalars is left adjoint to derived global sections. -/
def derivedPullbackTildeAdjunction :
    derivedPullbackTilde R X ⊣ derivedGlobalSections R X :=
  (pullbackTildeAdjunction R X).mapDerivedCategoryAdjunction

/-- The derived adjunction is compatible with integer shifts. -/
instance derivedPullbackTildeAdjunction_commShift :
    (derivedPullbackTildeAdjunction R X).CommShift ℤ :=
  (pullbackTildeAdjunction R X).mapDerivedCategoryAdjunction_commShift

/-- The regular module in degree `i` extends to the structure sheaf in the same degree. -/
def derivedPullbackTildeSingleSelfIso (i : ℤ) :
    (derivedPullbackTilde R X).obj ((singleFunctor _ i).obj (ModuleCat.of R R)) ≅
      (singleFunctor _ i).obj (𝟙_ X.Modules) :=
  ((pullbackTilde R X).mapDerivedCategorySingleFunctor i).app (ModuleCat.of R R) ≪≫
    (singleFunctor _ i).mapIso (pullbackTildeSelfIso R X)

@[reassoc]
lemma derivedPullbackTildeSingleSelfIso_hom (i : ℤ) :
    (derivedPullbackTildeSingleSelfIso R X i).hom =
      ((pullbackTilde R X).mapDerivedCategorySingleFunctor i).hom.app (ModuleCat.of R R) ≫
        (singleFunctor _ i).map (pullbackTildeSelfIso R X).hom := by rfl

@[reassoc]
lemma derivedPullbackTildeSingleSelfIso_inv (i : ℤ) :
    (derivedPullbackTildeSingleSelfIso R X i).inv =
      (singleFunctor _ i).map (pullbackTildeSelfIso R X).inv ≫
        ((pullbackTilde R X).mapDerivedCategorySingleFunctor i).inv.app (ModuleCat.of R R) := by rfl

/-- Under the regular-module identification, the derived unit is the ordinary unit
followed by the comparison to derived global sections. -/
@[reassoc]
lemma derivedPullbackTildeAdjunction_unit_singleSelf (i : ℤ) :
    (derivedPullbackTildeAdjunction R X).unit.app
          ((singleFunctor _ i).obj (ModuleCat.of R R)) ≫
        (derivedGlobalSections R X).map (derivedPullbackTildeSingleSelfIso R X i).hom =
      (singleFunctor _ i).map ((pullbackTildeAdjunction R X).homEquiv _ _
        (pullbackTildeSelfIso R X).hom) ≫
        ((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleUnit i).app (𝟙_ X.Modules) := by
  let a := pullbackTildeAdjunction R X
  let g := a.homEquiv _ _ (pullbackTildeSelfIso R X).hom
  rw [← (derivedPullbackTildeAdjunction R X).homEquiv_unit _ _
    (derivedPullbackTildeSingleSelfIso R X i).hom, ← Equiv.eq_symm_apply,
    Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have h := a.mapDerivedCategory_map_rightDerivedFunctorSingleUnit_app_comp_counit_app i
    (𝟙_ X.Modules)
  have hn := ((pullbackTilde R X).mapDerivedCategorySingleFunctor i).hom.naturality g
  simp only [Functor.comp_map] at hn
  erw [h, ← Category.assoc, hn]
  rw [derivedPullbackTildeSingleSelfIso_hom, Category.assoc, ← Functor.map_comp]
  erw [← a.homEquiv_counit _ _ g]
  simp [g]

/-- The derived unit on the regular module is invertible exactly when the ordinary
comparison with global functions is invertible and higher structure-sheaf cohomology vanishes. -/
theorem isIso_derivedPullbackTildeAdjunction_unit_singleSelf_iff :
    IsIso ((derivedPullbackTildeAdjunction R X).unit.app
      ((singleFunctor _ 0).obj (ModuleCat.of R R))) ↔
    Function.Bijective (baseRingToGlobalSections R X) ∧
      ∀ n : ℕ, 0 < n → Subsingleton (Cohomology (𝟙_ X.Modules) n) := by
  rw [← isIso_pullbackTildeAdjunction_homEquiv_self_iff]
  let g := (pullbackTildeAdjunction R X).homEquiv _ _ (pullbackTildeSelfIso R X).hom
  let F := globalSectionsBaseFunctor R X
  let M := 𝟙_ X.Modules
  let f := (singleFunctor _ 0).map g ≫ (F.rightDerivedFunctorSingleUnit 0).app M
  rw [← isIso_comp_right_iff _ ((derivedGlobalSections R X).map
    (derivedPullbackTildeSingleSelfIso R X 0).hom),
    derivedPullbackTildeAdjunction_unit_singleSelf, DerivedCategory.isIso_iff]
  have h₀ : IsIso ((homologyFunctor _ 0).map f) ↔ IsIso g := by
    have hu : IsIso (F.toRightDerivedZero.app M) := by infer_instance
    rw [Functor.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit,
      isIso_comp_left_iff, isIso_comp_right_iff] at hu
    dsimp only [f]
    rw [Functor.map_comp, isIso_comp_right_iff]
    exact NatIso.isIso_map_iff (singleFunctorCompHomologyFunctorIso _ 0) g
  constructor
  · intro h
    refine ⟨h₀.mp (h 0), fun n hn ↦ ?_⟩
    have : IsIso ((homologyFunctor _ n).map f) := h n
    refine ModuleCat.isZero_iff_subsingleton.mp
      (show IsZero (ModuleCat.of R (Cohomology M n)) from ?_)
    exact (isZero_of_isLE ((singleFunctor _ 0).obj (ModuleCat.of R R)) 0 n
      (by exact_mod_cast hn)).of_iso (((derivedGlobalSectionsHomologyIso R X n).app M).symm ≪≫
        (asIso ((homologyFunctor _ n).map f)).symm)
  · rintro ⟨h, hz⟩ i
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · exact (isZero_of_isGE ((singleFunctor _ 0).obj (ModuleCat.of R R)) 0 i hi).isIso
        (isZero_of_isGE _ 0 i hi) _
    · exact h₀.mpr h
    · lift i to ℕ using hi.le
      have hM : IsZero (ModuleCat.of R (Cohomology M i)) :=
        ModuleCat.isZero_iff_subsingleton.mpr (hz i (by exact_mod_cast hi))
      exact (isZero_of_isLE ((singleFunctor _ 0).obj (ModuleCat.of R R)) 0 i hi).isIso
        (hM.of_iso ((derivedGlobalSectionsHomologyIso R X i).app M)) _

end AlgebraicGeometry.Scheme.Modules
