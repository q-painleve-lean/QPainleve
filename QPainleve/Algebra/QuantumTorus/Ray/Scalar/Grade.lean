/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Flag
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intermediate

/-!
# Reading a ray refinement on a single quotient

The flag on the grade at degree `n` has the prescribed multiplicities
and the scalars multiplied by `q ^ n`. For a primitive ray it determines
all intermediate steps. Taking the quotient itself needs no primitivity.
-/

public noncomputable section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R W : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup W] [Module R W] {r : ℕ}
    {α : OrientedTorus o h q →ₐ[R] Module.End R W} {w : N}
    {P : ℤ → Submodule R W}

local notation "B" => α (of (ofAdd (o.intersectionForm w)))

namespace IsRayEquivariant

/-- Scalar flags in the actual quotient of two consecutive steps. -/
abbrev GradeFlag (hP : IsRayEquivariant α w P) (t : Fin r → R) (d : Fin r → ℕ) (n : ℤ) :=
  {A // IsScalarFlag
    (Subquotient.map B
      (hP.le_comap_of_apply_eq_zero (o.intersectionForm_self w) n)
      (hP.le_comap_of_apply_eq_zero (o.intersectionForm_self w) (n + 1)))
    (fun j ↦ Units.val (q ^ n) * t j) d ⊥ ⊤ A}

end IsRayEquivariant

namespace IsRayScalarFlag

variable {t : Fin r → R} {d : Fin r → ℕ}
    {C : ℤ → Fin (r + 1) → Submodule R W}

local notation "quot(" hP "," n "," t "," d ")" => Subquotient.scalarFlagEquiv B
  (IsRayEquivariant.le_comap_of_apply_eq_zero hP (o.intersectionForm_self w) n)
  (IsRayEquivariant.le_comap_of_apply_eq_zero hP (o.intersectionForm_self w) (n + 1))
  (fun j ↦ Units.val (q ^ n) * t j) d

/-- Pass to the grade of an ordered row. -/
def gradeFlag (H : IsRayScalarFlag α w P t d C) (n : ℤ) :
    H.isRayEquivariant.GradeFlag t d n :=
  (quot(H.isRayEquivariant,n,t,d) (Set.nonempty_Icc.mp ⟨_, (H.flag n).mem_Icc 0⟩)).symm
    ⟨C n, H.flag n⟩

@[simp] theorem intermediate_gradeFlag (H : IsRayScalarFlag α w P t d C)
    (n : ℤ) (j : Fin (r + 1)) :
    Subquotient.intermediate (P n) (P (n + 1)) ((H.gradeFlag n).val j) = C n j := by
  rw [gradeFlag, ← Subquotient.scalarFlagEquiv_apply
    (Set.nonempty_Icc.mp ⟨_, (H.flag n).mem_Icc 0⟩), Equiv.apply_symm_apply]

@[simp] theorem mk_mem_gradeFlag (H : IsRayScalarFlag α w P t d C)
    (n : ℤ) (j : Fin (r + 1)) (x : P n) :
    Submodule.Quotient.mk x ∈ (H.gradeFlag n).val j ↔ (x : W) ∈ C n j := by
  rw [← Subquotient.coe_mem_intermediate, intermediate_gradeFlag]

@[simp] theorem gradeFlag_zero (H : IsRayScalarFlag α w P t d C) (n : ℤ) :
    (H.gradeFlag n).val 0 = ⊥ :=
  (H.gradeFlag n).property.first

@[simp] theorem gradeFlag_last (H : IsRayScalarFlag α w P t d C) (n : ℤ) :
    (H.gradeFlag n).val (Fin.last r) = ⊤ :=
  (H.gradeFlag n).property.last

/-- On a primitive ray the flag on one quotient determines and realizes
the entire refinement, with no restriction on the chosen degree. -/
def gradeFlagEquiv (hP : IsRayEquivariant α w P) (hw : IsPrimitive w) (t : Fin r → R)
    (d : Fin r → ℕ) (n : ℤ) (hle : P (n + 1) ≤ P n) :
    {C // IsRayScalarFlag α w P t d C} ≃ hP.GradeFlag t d n :=
  (evalEquiv hw hP t d n).trans (quot(hP,n,t,d) hle).symm

@[simp] theorem gradeFlagEquiv_apply (hP : IsRayEquivariant α w P) (hw : IsPrimitive w)
    (n : ℤ) (hle : P (n + 1) ≤ P n) (C : {C // IsRayScalarFlag α w P t d C}) :
    gradeFlagEquiv hP hw t d n hle C = C.property.gradeFlag n := by
  rw [gradeFlagEquiv, Equiv.trans_apply, gradeFlag]
  exact congrArg (quot(hP,n,t,d) hle).symm (Subtype.ext (evalEquiv_apply hw hP t d n C))

/-- Recover any stage from a flag in a single quotient using any
character of the required degree. -/
theorem gradeFlagEquiv_symm_apply (hP : IsRayEquivariant α w P) (hw : IsPrimitive w)
    (n : ℤ) (hle : P (n + 1) ≤ P n) (A : hP.GradeFlag t d n) (k : ℤ) (χ : Dual ℤ N)
    (hχ : χ w = k - n) (j : Fin (r + 1)) :
    ((gradeFlagEquiv hP hw t d n hle).symm A).val k j =
      α (of (ofAdd χ)) • Subquotient.intermediate (P n) (P (n + 1)) (A.val j) := by
  rw [gradeFlagEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    evalEquiv_symm_apply hw hP t d n _ k χ hχ, Subquotient.scalarFlagEquiv_apply]

end IsRayScalarFlag

end QPainleve.IntegralTorus
