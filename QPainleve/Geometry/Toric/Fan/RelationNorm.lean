/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm
public import QPainleve.Geometry.Toric.Fan.Charge
public import QPainleve.Geometry.Toric.Fan.CyclicOrder.Basic

import TauCeti.Data.ZMod.Basic
import TauCeti.LinearAlgebra.Determinant.Cons

/-!
# Comparing angular order with a fan marking

A step through the angular cut must end at a ray of least angle. Otherwise
that ray would lie strictly between the two rays of a regular cone. Thus
the ray numbering after rotation agrees with the polar-angle order.
-/

public section

open QPainleve QPainleve.Toric

namespace TauCeti.Toric.Fan

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Fintype ι]
  (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular)
  {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
  (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
    ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)

section

variable (s : ι → Φ.Ray)

local notation "W" =>
  LinearMap.ker (Fintype.linearCombination ℤ (Ray.primitiveGenerator (Phi := Φ) ∘ s))

/-- The charge kernel of a fan marking is the relation module on the same labels. -/
noncomputable def rayChargeKernelEquiv : (rayChargeMap s).ker ≃ₗ[ℤ] W :=
  LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (rayChargeMap_eq_linearCombination s))

@[simp] theorem rayChargeKernelEquiv_apply (x : (rayChargeMap s).ker) :
    (rayChargeKernelEquiv s x).val = x.val := (rfl)

@[simp] theorem rayChargeKernelEquiv_symm_apply (x : W) :
    ((rayChargeKernelEquiv s).symm x).val = x.val := (rfl)

end

local notation "r(" j ")" => Ray.primitiveGenerator (Phi := Φ) (u j)
local notation "a(" j ")" => chargeAngle b (r(j))

omit [NeZero n] in
include hu hΦ in
private theorem chargeAngle_lt_succ_of_ne_min {k : ZMod n} (hk : ∀ j, a(k) ≤ a(j))
    (j : ZMod n) (hne : j + 1 ≠ k) : a(j) < a(j + 1) := by
  have hd := (hu j).1
  have hpos : 0 < b.detDualEquiv (r(j)) (r(j + 1)) := by rw [hd]; exact zero_lt_one
  by_contra! hle
  have hlt : a(j + 1) < a(j) := hle.lt_of_ne fun he ↦
    hpos.ne' (detDualEquiv_eq_zero_of_chargeAngle_eq b he.symm)
  have he := (mem_arc_iff b hpos (u k).primitiveGenerator_ne_zero).mpr (by
    rw [ite_eq_left hlt]
    exact .inr (hk (j + 1)))
  obtain ⟨σ, hp, hq⟩ := (hu j).2
  have hreg := (isRegular_iff.mp hΦ) _ σ.property
  have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  have hx := b.det_vecCons_fin_two_smul_eq_sub (r(j)) (r(j + 1)) (r(k))
  rw [← b.detDualEquiv_apply, ← b.detDualEquiv_apply, ← b.detDualEquiv_apply,
    hd, one_smul, b.detDualEquiv_swap (r(k)) (r(j)), neg_smul, sub_neg_eq_add] at hx
  have hmem := ray_toCone_le_of_eq_nonneg_smul_add (u k) σ hp hq he.2 he.1.le hx
  have hjk := (ray_eq_or_eq_of_le hreg hN
    (Ray.ne_of_detDualEquiv_ne_zero b hpos.ne') hp hq hmem).resolve_right
      (u.injective.ne hne.symm)
  rw [hjk, b.detDualEquiv_self] at he
  exact lt_irrefl _ he.1

include hu hΦ in
/-- The oriented fan marking computes the charge-family relation norm, independently
of its starting ray. -/
theorem relationNorm_eq_of_cyclicRayNumbering (s : ι → Φ.Ray) :
    relationNorm b (Ray.primitiveGenerator (Phi := Φ) ∘ s) =
      orderedRelationNorm b (Ray.primitiveGenerator (Phi := Φ) ∘ s)
        (fun j ↦ (u.symm (s j)).val) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun j ↦ a(j)) Finset.univ_nonempty
  have hmin (j) : a(k) ≤ a(j) := hk j (Finset.mem_univ _)
  let A : ℕ → ℝ := fun j ↦ a((j : ZMod n) + k)
  have hA : StrictMonoOn A (Set.Iio n) := by
    refine strictMonoOn_of_lt_succ Set.ordConnected_Iio fun j _ _ hj ↦ ?_
    change j + 1 < n at hj
    have hn : (j : ZMod n) + k + 1 ≠ k := by
      rw [add_right_comm, ne_eq, add_eq_right, ← Nat.cast_add_one, ← ZMod.val_eq_zero,
        ZMod.val_natCast_of_lt hj]
      omega
    simpa [A, Nat.cast_add, add_right_comm] using
      chargeAngle_lt_succ_of_ne_min b hΦ u hu hmin _ hn
  let q := fun j ↦ (u.symm (s j) - k).val
  have he (j) : chargeAngle b (s j).primitiveGenerator = A (q j) := by
    simp [q, A]
  rw [← orderedRelationNorm_rotate b _ (fun j ↦ (u.symm (s j)).val) q k.val]
  · ext x
    rw [orderedRelationNorm_apply, relationNorm_apply]
    apply congrArg (fun Q : QuadraticForm ℤ (ι → ℤ) ↦ Q x.val)
    symm
    refine chargeNorm_congr b _ q _ fun j l _ ↦ ?_
    symm
    simp only [Function.comp_apply, he]
    exact hA.lt_iff_lt (ZMod.val_lt _) (ZMod.val_lt _)
  · intro j l _
    have hj := (u.symm (s j)).val_lt
    have hl := (u.symm (s l)).val_lt
    simp only [q, ZMod.val_sub_eq_ite]
    have hb := k.val_lt
    split_ifs <;> omega

end TauCeti.Toric.Fan
