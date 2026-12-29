/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Euler.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
import TauCeti.RingTheory.Length.Free

/-! # Euler characteristic of derived global sections of a sheaf -/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

local notation "F" => derivedGlobalSections k X

/-- At degree zero the cohomology comparison identifies the two Euler
characteristics, even with the totalized dimension and sum conventions. -/
private theorem homologyEulerChar_derivedGlobalSections_singleFunctor_zero (M : X.Modules) :
    homologyEulerChar ((F).obj ((singleFunctor X.Modules 0).obj M)) = lengthEulerChar k M := by
  rw [homologyEulerChar_eq_finsum_nat_of_isGE_zero, lengthEulerChar_def]
  apply finsum_congr
  intro i
  let e : (homologyFunctor (ModuleCat.{u} k) i).obj
      ((F).obj ((singleFunctor X.Modules 0).obj M)) ≅ ModuleCat.of k (Cohomology M i) :=
    (derivedGlobalSectionsHomologyIso k X i).app M
  rw [Module.toNat_length_eq_finrank, e.toLinearEquiv.finrank_eq]

/-- A sheaf in degree `i` contributes the sign `(-1)^i`. -/
@[simp] theorem homologyEulerChar_derivedGlobalSections_singleFunctor (i : ℤ) (M : X.Modules) :
    homologyEulerChar ((F).obj ((singleFunctor X.Modules i).obj M)) =
      (i.negOnePow : ℤ) • lengthEulerChar k M := by
  let e : (F).obj ((singleFunctor X.Modules i).obj M) ≅
      ((F).obj ((singleFunctor X.Modules 0).obj M))⟦-i⟧ :=
    (F).mapIso (((singleFunctors X.Modules).shiftIso (-i) i 0 (neg_add_cancel i)).symm.app M) ≪≫
      ((F).commShiftIso (-i)).app _
  rw [homologyEulerChar_eq_of_iso e, homologyEulerChar_shift,
    homologyEulerChar_derivedGlobalSections_singleFunctor_zero, Int.negOnePow_neg, smul_eq_mul]

end AlgebraicGeometry.Scheme.Modules
