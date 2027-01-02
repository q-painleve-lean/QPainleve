/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Surjectivity
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport
import TauCeti.Algebra.Group.Action.Pow

/-!
# Ordered refinements of a primitive ray

A scalar flag between two adjacent steps extends uniquely to all
degrees. Equivariance is imposed on every intermediate row. Neither the
choice of a degree-one character nor a distinguished test degree belongs
to the data.
-/

public noncomputable section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule
open LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R W : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup W] [Module R W] {r : ℕ}

local notation "β(" w ")" => of (ofAdd (o.intersectionForm w))

/-- The ordered scalar flags between consecutive steps of a ray row.
Each intermediate stage is itself equivariant for the whole torus. -/
structure IsRayScalarFlag (α : OrientedTorus o h q →ₐ[R] Module.End R W) (w : N)
    (P : ℤ → Submodule R W) (t : Fin r → R) (d : Fin r → ℕ)
    (C : ℤ → Fin (r + 1) → Submodule R W) : Prop where
  equivariant : ∀ j, IsRayEquivariant α w (fun k ↦ C k j)
  flag : ∀ k, IsScalarFlag (α β(w)) (fun i ↦ Units.val (q ^ k) * t i) d
    (P (k + 1)) (P k) (C k)

namespace IsRayScalarFlag

variable {α : OrientedTorus o h q →ₐ[R] Module.End R W} {w : N}
    {P : ℤ → Submodule R W} (hw : IsPrimitive w) (hP : IsRayEquivariant α w P)
    (t : Fin r → R) (d : Fin r → ℕ) (n : ℤ)

section

variable {t d} {C : ℤ → Fin (r + 1) → Submodule R W} (H : IsRayScalarFlag α w P t d C)

include H

/-- The upper endpoints form an equivariant row. -/
theorem row_equivariant : IsRayEquivariant α w P := by
  simpa only [fun n ↦ (H.flag n).last] using H.equivariant (Fin.last r)

/-- The endpoints of the ordered flags force the row to be decreasing. -/
theorem antitone : Antitone P := by
  apply antitone_int_of_succ_le
  intro i
  exact le_trans ((H.flag i).mem_Icc 0).1 ((H.flag i).mem_Icc 0).2

end

local notation "H(" k "," C ")" => IsScalarFlag (α β(w))
  (fun i ↦ Units.val (q ^ k) * t i) d (P (k + 1)) (P k) C

include hP in
private theorem translate {χ : Dual ℤ N} (hχ : χ w = 1)
    {C : Fin (r + 1) → Submodule R W} (hc : H(n,C)) :
    IsRayScalarFlag α w P t d
      (fun k j ↦ (rayOperatorEquiv o h q hχ α).X ^ (k - n) • C j) := by
  let A := rayOperatorEquiv o h q hχ α
  obtain ⟨hx, hf⟩ := (isRayEquivariant_iff α hχ P).mp hP
  have he : A.F.val = α β(w) := rayOperatorEquiv_F o h q hχ α
  rw [← he] at hc
  constructor
  · intro j
    have hj : A.F • C j = C j := hc.map_eq_self_of_map_last (hf n) j
    let U : {U : Submodule R W // α β(w) • U = U} :=
      ⟨C j, by rw [← he]; exact hj⟩
    rw [isRayEquivariant_def]
    intro ψ k
    have hu := (isRayEquivariant_def _ _ _).mp (rayOrderIso α hχ U).property ψ (k - n)
    rw [rayOrderIso_apply, rayOrderIso_apply, show k - n + ψ w = k + ψ w - n by omega] at hu
    exact hu
  · intro k
    let e := toLinearEquiv (A.X ^ (k - n))
    have ht (x : W) : A.F.val (e x) = (↑(q ^ (k - n)) : R) • e (A.F.val x) := by
      have hh := A.zpow_comm 1 (k - n)
      rw [zpow_one, one_mul] at hh
      change (A.F * A.X ^ (k - n)) • x = _
      rw [hh, mul_smul, mul_smul]
      rfl
    have hl (l : ℤ) : (P l).map e.toLinearMap = P (l + (k - n)) := by
      simpa using! zpow_smul_eq_add_zsmul hx (k - n) l
    have hm := hc.map e ht
    rw [hl, hl, show n + 1 + (k - n) = k + 1 by omega, add_sub_cancel, he] at hm
    simp only [← mul_assoc, ← Units.val_mul, ← zpow_add, sub_add_cancel] at hm
    exact hm

/-- Agreement at a single degree characterizes the entire ordered
refinement among families whose individual stages are equivariant. -/
theorem eq_of_apply_eq {C D : ℤ → Fin (r + 1) → Submodule R W} {t : Fin r → R}
    {d : Fin r → ℕ} (hc : IsRayScalarFlag α w P t d C)
    (hd : ∀ j, IsRayEquivariant α w (fun k ↦ D k j))
    (hw : IsPrimitive w) {n : ℤ} (he : C n = D n) : C = D := by
  funext k j
  exact congrFun ((hc.equivariant j).eq_of_apply_eq hw (hd j) (k := n) (congrFun he j)) k

/-- Evaluation in any single degree classifies the ordered refinements
of a primitive equivariant row. -/
def evalEquiv :
    {C // IsRayScalarFlag α w P t d C} ≃ {C // H(n,C)} := by
  refine Equiv.ofBijective (fun C ↦ ⟨C.val n, C.property.flag n⟩) ⟨?_, ?_⟩
  · intro C D he
    exact Subtype.ext (C.property.eq_of_apply_eq D.property.equivariant hw
      (n := n) (congrArg Subtype.val he))
  · intro C
    obtain ⟨χ, hχ⟩ := isPrimitive_def.mp hw
    refine ⟨⟨_, translate hP t d n hχ C.property⟩, Subtype.ext ?_⟩
    funext j
    change (rayOperatorEquiv o h q hχ α).X ^ (n - n) • C.val j = C.val j
    rw [sub_self, zpow_zero, one_smul]

@[simp] theorem evalEquiv_apply (C : {C // IsRayScalarFlag α w P t d C}) :
    (evalEquiv hw hP t d n C).val = C.val n := by rfl

/-- The extension is computed by any character of degree `k - n`. -/
theorem evalEquiv_symm_apply (C : {C // H(n,C)}) (k : ℤ)
    (χ : Dual ℤ N) (hχ : χ w = k - n) (j : Fin (r + 1)) :
    ((evalEquiv hw hP t d n).symm C).val k j = α (of (ofAdd χ)) • C.val j := by
  let D := (evalEquiv hw hP t d n).symm C
  have he : D.val n = C.val := by
    rw [← evalEquiv_apply hw hP t d n D]
    exact congrArg Subtype.val ((evalEquiv hw hP t d n).apply_symm_apply C)
  have ht := (isRayEquivariant_def _ _ _).mp (D.property.equivariant j) χ n
  rw [hχ, add_sub_cancel, he] at ht
  exact ht.symm

end IsRayScalarFlag

end QPainleve.IntegralTorus
