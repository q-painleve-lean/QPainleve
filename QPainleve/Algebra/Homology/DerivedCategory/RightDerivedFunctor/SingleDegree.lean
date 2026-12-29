/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology

/-! # Right derived functors on objects placed in an arbitrary degree -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w u' v' w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
    [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] (n : ℤ)

/-- The cohomology in degree `n+i` of the total right derived functor on
an object placed in degree `n` computes the classical right derived functor
of index `i`. -/
def rightDerivedFunctorSingleHomologyIso (i : ℕ) (j : ℤ) (h : n + i = j) :
    singleFunctor C n ⋙ F.rightDerivedFunctor ⋙ homologyFunctor D j ≅
      F.rightDerived i :=
  isoWhiskerLeft (singleFunctor C n ⋙ F.rightDerivedFunctor)
      ((homologyFunctor D 0).shiftIso n (i : ℤ) j h).symm ≪≫
    isoWhiskerLeft (singleFunctor C n) (isoWhiskerRight
      (F.rightDerivedFunctor.commShiftIso n).symm (homologyFunctor D (i : ℤ))) ≪≫
    isoWhiskerRight ((singleFunctors C).shiftIso n 0 n (add_zero n))
      (F.rightDerivedFunctor ⋙ homologyFunctor D (i : ℤ)) ≪≫
    F.rightDerivedFunctorHomologyIso i

@[simp] theorem rightDerivedFunctorSingleHomologyIso_hom_app
    (i : ℕ) (j : ℤ) (h : n + i = j) (M : C) :
    (F.rightDerivedFunctorSingleHomologyIso n i j h).hom.app M =
      ((homologyFunctor D 0).shiftIso n (i : ℤ) j h).inv.app
          (F.rightDerivedFunctor.obj ((singleFunctor C n).obj M)) ≫
        (homologyFunctor D i).map
          ((F.rightDerivedFunctor.commShiftIso n).inv.app ((singleFunctor C n).obj M)) ≫
        (homologyFunctor D i).map (F.rightDerivedFunctor.map
          (((singleFunctors C).shiftIso n 0 n (add_zero n)).hom.app M)) ≫
        (F.rightDerivedFunctorHomologyIso i).hom.app M := by rfl

@[simp] theorem rightDerivedFunctorSingleHomologyIso_inv_app
    (i : ℕ) (j : ℤ) (h : n + i = j) (M : C) :
    (F.rightDerivedFunctorSingleHomologyIso n i j h).inv.app M =
      (F.rightDerivedFunctorHomologyIso i).inv.app M ≫
        (homologyFunctor D i).map (F.rightDerivedFunctor.map
          (((singleFunctors C).shiftIso n 0 n (add_zero n)).inv.app M)) ≫
        (homologyFunctor D i).map
          ((F.rightDerivedFunctor.commShiftIso n).hom.app ((singleFunctor C n).obj M)) ≫
        ((homologyFunctor D 0).shiftIso n (i : ℤ) j h).hom.app
          (F.rightDerivedFunctor.obj ((singleFunctor C n).obj M)) := by
  simp [rightDerivedFunctorSingleHomologyIso]

variable [PreservesFiniteLimits F]

/-- In the original degree, left exactness identifies the cohomology with
the underived functor. Higher direct images need not vanish. -/
def rightDerivedFunctorSingleSelfIso :
    singleFunctor C n ⋙ F.rightDerivedFunctor ⋙ homologyFunctor D n ≅ F :=
  F.rightDerivedFunctorSingleHomologyIso n 0 n (add_zero n) ≪≫ (asIso F.toRightDerivedZero).symm

@[simp] theorem rightDerivedFunctorSingleSelfIso_hom_app (M : C) :
    (F.rightDerivedFunctorSingleSelfIso n).hom.app M =
      (F.rightDerivedFunctorSingleHomologyIso n 0 n (add_zero n)).hom.app M ≫
        CategoryTheory.inv (F.toRightDerivedZero.app M) := by
  simp [rightDerivedFunctorSingleSelfIso]

@[simp] theorem rightDerivedFunctorSingleSelfIso_inv_app (M : C) :
    (F.rightDerivedFunctorSingleSelfIso n).inv.app M =
      F.toRightDerivedZero.app M ≫
        (F.rightDerivedFunctorSingleHomologyIso n 0 n (add_zero n)).inv.app M := by rfl

/-- In degree zero the single-object comparison has no shift factors. -/
@[simp↓] theorem rightDerivedFunctorSingleSelfIso_zero_hom_app (M : C) :
    (F.rightDerivedFunctorSingleSelfIso 0).hom.app M =
      (F.rightDerivedFunctorHomologyIso 0).hom.app M ≫
        CategoryTheory.inv (F.toRightDerivedZero.app M) := by
  rw [rightDerivedFunctorSingleSelfIso_hom_app]
  congr 1
  simp only [rightDerivedFunctorSingleHomologyIso_hom_app,
    Functor.commShiftIso_zero, Functor.CommShift.isoZero_inv_app,
    SingleFunctors.shiftIso_zero_hom_app, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp ((F.rightDerivedFunctorHomologyIso 0).hom.app M)]
  congr 1
  simp only [Int.cast_ofNat_Int, comp_obj, shiftIso_zero_inv_app, id_obj, map_comp,
    Category.assoc, cancelIso, Category.comp_id]
  exact ((homologyFunctor D 0).mapIso ((shiftFunctorZero _ ℤ).app
    (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M)))).inv_hom_id

end CategoryTheory.Functor
