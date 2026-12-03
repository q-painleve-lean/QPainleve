/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef
public import TauCeti.AlgebraicGeometry.Curves.Basic

/-!
# Nefness tested on proper curves

Proper-curve nefness applies to arbitrary schemes over a field. On proper schemes it agrees
with Tau Ceti's `LineBundleClass.IsNef`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (.of k))

/-- A line-bundle class has nonnegative degree on every proper integral closed curve. -/
def IsNefOnProperCurves (a : LineBundleClass X) : Prop :=
  ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ X)
    [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ x → 0 ≤ intersectionNumber k i a

/-- Proper-curve nefness is nonnegative restriction degree on all proper integral
closed curves. -/
theorem isNefOnProperCurves_iff (a : LineBundleClass X) :
    IsNefOnProperCurves k x a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ X)
        [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ x → 0 ≤ intersectionNumber k i a :=
  Iff.rfl

variable {k x}

/-- A class nef on proper curves has nonnegative degree on each such curve. -/
theorem IsNefOnProperCurves.intersectionNumber_nonneg {a : LineBundleClass X}
    (ha : IsNefOnProperCurves k x a) {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [C.IsCurveOver k] (i : C ⟶ X) [IsClosedImmersion i]
    (hi : C ↘ Spec (.of k) = i ≫ x) : 0 ≤ intersectionNumber k i a :=
  (isNefOnProperCurves_iff k x a).mp ha C i hi

/-- Nefness gives nonnegative intersection numbers on proper integral closed curves. -/
theorem IsNef.isNefOnProperCurves {a : LineBundleClass X} (ha : IsNef k x a) :
    IsNefOnProperCurves k x a :=
  fun C _ _ i _ hi ↦
    ha.intersectionNumber_nonneg i hi (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k)

/-- Every integral closed curve in a proper scheme is proper, so proper-curve nefness
on that scheme gives nefness. -/
theorem IsNefOnProperCurves.isNef [IsProper x] {a : LineBundleClass X}
    (ha : IsNefOnProperCurves k x a) : IsNef k x a := by
  refine (isNef_iff k x a).mpr fun C _ _ i _ hi hdim ↦ ?_
  have : IsProper (C ↘ Spec (.of k)) := hi.symm ▸ inferInstanceAs (IsProper (i ≫ x))
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdim⟩
  exact ha C i hi

end TauCeti.AlgebraicGeometry.LineBundleClass
