/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Single
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Regular
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections

/-! # Representability of derived global sections in each degree -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

open DerivedCategory CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

section

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

variable {X} (K : DerivedCategory X.Modules) (n : ℤ)

local notation "E" => (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (𝟙_ X.Modules))

/-- The structure sheaf represents cohomology of derived global sections
over the base ring. This uses the projectivity of the regular module and
allows an arbitrary structure morphism. -/
def unitHomShiftEquivDerivedGlobalSections :
    (E ⟶ K⟦n⟧) ≃ₗ[R] (homologyFunctor (ModuleCat.{u} R) n).obj
      ((derivedGlobalSections R X).obj K) :=
  (Linear.homCongr R ((singleFunctor X.Modules 0).mapIso
    (pullbackTildeSelfIso R X).symm) (Iso.refl _)).trans <|
    ((pullbackTildeAdjunction R X).singleHomRightDerivedFunctorEquiv R (ModuleCat.of R R) 0
      (K⟦n⟧)).trans <|
    (Linear.homCongr R (Iso.refl _)
      (((derivedGlobalSections R X).commShiftIso n).app K)).trans
        (homFromRegularShiftLinearEquiv _ n)

theorem unitHomShiftEquivDerivedGlobalSections_apply (f : E ⟶ K⟦n⟧) :
    unitHomShiftEquivDerivedGlobalSections R K n f =
      homFromRegularShiftLinearEquiv ((derivedGlobalSections R X).obj K) n
        ((pullbackTildeAdjunction R X).singleHomRightDerivedFunctorEquiv R (ModuleCat.of R R) 0
          (K⟦n⟧) ((singleFunctor X.Modules 0).map (pullbackTildeSelfIso R X).hom ≫ f) ≫
          ((derivedGlobalSections R X).commShiftIso n).hom.app K) := by
  simp [unitHomShiftEquivDerivedGlobalSections, Linear.homCongr_apply]

variable {K} {L : DerivedCategory X.Modules}

@[simp]
theorem unitHomShiftEquivDerivedGlobalSections_naturality (f : K ⟶ L) (a : E ⟶ K⟦n⟧) :
    unitHomShiftEquivDerivedGlobalSections R L n (a ≫ f⟦n⟧') =
      (homologyFunctor (ModuleCat.{u} R) n).map ((derivedGlobalSections R X).map f)
        (unitHomShiftEquivDerivedGlobalSections R K n a) := by
  rw [unitHomShiftEquivDerivedGlobalSections_apply, unitHomShiftEquivDerivedGlobalSections_apply,
    ← Category.assoc, Adjunction.singleHomRightDerivedFunctorEquiv_naturality, Category.assoc]
  have h := ((derivedGlobalSections R X).commShiftIso n).hom.naturality f
  simp only [Functor.comp_map] at h
  rw [h, ← Category.assoc, homFromRegularShiftLinearEquiv_naturality]

theorem unitHomShiftEquivDerivedGlobalSections_symm_naturality (f : K ⟶ L)
    (x : (homologyFunctor (ModuleCat.{u} R) n).obj ((derivedGlobalSections R X).obj K)) :
    (unitHomShiftEquivDerivedGlobalSections R L n).symm
      ((homologyFunctor _ n).map ((derivedGlobalSections R X).map f) x) =
        (unitHomShiftEquivDerivedGlobalSections R K n).symm x ≫ f⟦n⟧' := by
  apply (unitHomShiftEquivDerivedGlobalSections R L n).injective
  simp

end

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [HasDerivedCategory.{u} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} R)] (n : ℤ)

local notation "E" => (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (𝟙_ X.Modules))

/-- The representability isomorphism as an isomorphism of module-valued functors
when the morphisms and coefficients live in the same universe. -/
def unitCoyonedaShiftIsoDerivedGlobalSections :
    shiftFunctor (DerivedCategory X.Modules) n ⋙
      (linearCoyoneda R _).obj (.op E) ≅
    derivedGlobalSections R X ⋙ homologyFunctor (ModuleCat.{u} R) n :=
  NatIso.ofComponents (fun K ↦ (unitHomShiftEquivDerivedGlobalSections R K n).toModuleIso)
    (fun {_ _} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun a ↦
      unitHomShiftEquivDerivedGlobalSections_naturality R n f a)

@[simp]
theorem unitCoyonedaShiftIsoDerivedGlobalSections_hom_app (K : DerivedCategory X.Modules)
    (a : E ⟶ K⟦n⟧) :
    dsimp% (unitCoyonedaShiftIsoDerivedGlobalSections R X n).hom.app K a =
      unitHomShiftEquivDerivedGlobalSections R K n a := by rfl

@[simp]
theorem unitCoyonedaShiftIsoDerivedGlobalSections_inv_app (K : DerivedCategory X.Modules)
    (x : (homologyFunctor (ModuleCat.{u} R) n).obj ((derivedGlobalSections R X).obj K)) :
    dsimp% (unitCoyonedaShiftIsoDerivedGlobalSections R X n).inv.app K x =
      (unitHomShiftEquivDerivedGlobalSections R K n).symm x := by rfl

end AlgebraicGeometry.Scheme.Modules
