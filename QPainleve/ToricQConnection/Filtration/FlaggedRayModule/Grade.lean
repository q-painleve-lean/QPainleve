/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Grade
public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Basic

/-!
# Presenting ordered ray modules by flags on the grades

The affine description by inverse images agrees with the description by
flags on actual quotients. The test degree may be chosen independently
on every ray, and preservation of these quotient flags detects morphisms.
-/

public noncomputable section

open scoped Pointwise
open CategoryTheory Module Submodule TauCeti Multiplicative TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

universe u w

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]

namespace FlaggedRayModule

variable {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {r : ι → ℕ} {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {X Y : FlaggedRayModule.{u, w} o h q v t d}

section

variable (hv : ∀ i, IsPrimitive (v i)) (k : ι → ℤ)

local notation "A(" W "," i "," n ")" =>
  IsRayEquivariant.GradeFlag (RayModule.equivariant W i) (t i) (d i) n
local notation "e(" W "," i ")" => IsRayScalarFlag.gradeFlagEquiv
  (RayModule.equivariant W i) (hv i) (t i) (d i) (k i)
  (RayModule.antitone W i (Int.le_add_one (le_refl (k i))))

/-- Extend a flag on one quotient of each primitive ray to an ordered
refinement of an integral ray module. -/
@[expose] def ofGradeFlags (W : RayModule.{u, w} o h q v)
    (F : ∀ i, A(W,i,k i)) : FlaggedRayModule o h q v t d where
  underlying := W
  stage i := ((e(W,i)).symm (F i)).val
  flag i := ((e(W,i)).symm (F i)).property

@[simp] theorem ofGradeFlags_underlying (W : RayModule.{u, w} o h q v)
    (F : ∀ i, A(W,i,k i)) : (ofGradeFlags hv k W F).underlying = W := by rfl

/-- Formula for the stage at any degree, independent of how the
translating character is chosen. -/
theorem ofGradeFlags_stage (W : RayModule.{u, w} o h q v)
    (F : ∀ i, A(W,i,k i)) (i : ι) (n : ℤ) (χ : Dual ℤ N)
    (hχ : χ (v i) = n - k i) (j : Fin (r i + 1)) :
    (ofGradeFlags hv k W F).stage i n j = W.action (of (ofAdd χ)) •
      Subquotient.intermediate (W.step i (k i)) (W.step i (k i + 1)) ((F i).val j) :=
  IsRayScalarFlag.gradeFlagEquiv_symm_apply _ (hv i) (k i)
    (W.antitone i (Int.le_add_one (le_refl (k i)))) (F i) n χ hχ j

@[simp] theorem gradeFlag_ofGradeFlags (W : RayModule.{u, w} o h q v)
    (F : ∀ i, A(W,i,k i)) (i : ι) :
    ((ofGradeFlags hv k W F).flag i).gradeFlag (k i) = F i := by
  exact ((IsRayScalarFlag.gradeFlagEquiv_apply _ (hv i) (k i) _
    ((e(W,i)).symm (F i))).symm.trans ((e(W,i)).apply_symm_apply (F i)))

@[simp] theorem ofGradeFlags_stage_self (W : RayModule.{u, w} o h q v)
    (F : ∀ i, A(W,i,k i)) (i : ι) (j : Fin (r i + 1)) :
    (ofGradeFlags hv k W F).stage i (k i) j =
      Subquotient.intermediate (W.step i (k i)) (W.step i (k i + 1)) ((F i).val j) := by
  rw [← ((ofGradeFlags hv k W F).flag i).intermediate_gradeFlag (k i) j,
    gradeFlag_ofGradeFlags]
  rfl

/-- Passing to the quotients and extending gives the original object,
including its stages at every degree. -/
@[simp] theorem ofGradeFlags_gradeFlag (X : FlaggedRayModule.{u, w} o h q v t d) :
    ofGradeFlags hv k X.underlying (fun i ↦ (X.flag i).gradeFlag (k i)) = X := by
  have he (i : ι) : (e(X.underlying,i)).symm ((X.flag i).gradeFlag (k i)) =
      ⟨X.stage i, X.flag i⟩ :=
    (Equiv.symm_apply_eq _).mpr (IsRayScalarFlag.gradeFlagEquiv_apply
      _ (hv i) (k i) _ ⟨X.stage i, X.flag i⟩).symm
  unfold ofGradeFlags
  congr 1
  funext i
  exact congrArg Subtype.val (he i)

end

/-- A morphism preserves an intermediate submodule precisely when the
induced map on that grade preserves the corresponding flag stage. -/
theorem mapsTo_stage_iff (f : X.underlying ⟶ Y.underlying)
    (i : ι) (n : ℤ) (j : Fin (r i + 1)) :
    Set.MapsTo f.linear (X.stage i n j) (Y.stage i n j) ↔
      Set.MapsTo (Subquotient.map f.linear (f.mapsTo i n) (f.mapsTo i (n + 1)))
        (((X.flag i).gradeFlag n).val j) (((Y.flag i).gradeFlag n).val j) := by
  rw [← (X.flag i).intermediate_gradeFlag n j, ← (Y.flag i).intermediate_gradeFlag n j]
  exact Subquotient.intermediate_le_comap_iff f.linear (f.mapsTo i n) (f.mapsTo i (n + 1)) _ _

/-- Each interior flag position may be inspected at its own degree.
On primitive rays with interior positions these quotient tests suffice
to lift any given filtered intertwiner, including noninvertible ones. -/
theorem mem_homSpace_iff_gradeFlag (hv : ∀ i, 1 < r i → IsPrimitive (v i))
    (l : ∀ i, Fin (r i + 1) → ℤ) (f : X.underlying ⟶ Y.underlying) :
    f ∈ X.homSpace Y ↔ ∀ i j, j ≠ 0 → j ≠ Fin.last (r i) →
      Set.MapsTo (Subquotient.map f.linear (f.mapsTo i (l i j)) (f.mapsTo i (l i j + 1)))
        (((X.flag i).gradeFlag (l i j)).val j) (((Y.flag i).gradeFlag (l i j)).val j) := by
  rw [mem_homSpace_iff_mapsTo hv _ l]
  simp only [mapsTo_stage_iff]

end FlaggedRayModule

end QPainleve.IntegralTorus
