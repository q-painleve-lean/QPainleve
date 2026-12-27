/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm
public import QPainleve.Geometry.Toric.Fan.Adjacency

import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.Periodic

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

local notation "r(" j ")" => Ray.primitiveGenerator (Phi := Φ) (u j)
local notation "z(" j ")" => (Int.castRingHom ℝ) ∘ b.equivFun (r(j))
local notation "a(" j ")" => chargeAngle b (r(j))

omit [NeZero n] in
include hu hΦ in
private theorem chargeAngle_lt_succ_of_ne_min {k : ZMod n} (hk : ∀ j, a(k) ≤ a(j))
    (j : ZMod n) (hne : j + 1 ≠ k) : a(j) < a(j + 1) := by
  simp only [chargeAngle_def] at hk ⊢
  have hd := (hu j).1
  have hdet : 0 < (Pi.basisFun ℝ (Fin 2)).detDualEquiv (z(j)) (z(j + 1)) := by
    rw [detDualEquiv_realCoords, hd, Int.cast_one]
    exact zero_lt_one
  have hz (t : ZMod n) : (z(t)) ≠ 0 := by
    intro he
    have := (hu t).1
    have hd' := detDualEquiv_realCoords b (r(t)) (r(t + 1))
    rw [he, map_zero, LinearMap.zero_apply, this, Int.cast_one] at hd'
    exact zero_ne_one hd'
  have step := polarAngle_step hdet
  split at step
  · have hm := det₂_nonneg_iff_mem_angleInterval (hz j) (hz (j + 1)) (hz k) rfl
      (Or.inr rfl) step
    have hs : polarAngle (z(j)) ≤ polarAngle (z(k)) + 2 * Real.pi := by
      exact le_trans (polarAngle_bounds _).2.le (le_add_of_nonneg_left (polarAngle_bounds _).1)
    have hpos := hm.mpr ⟨_, Or.inr rfl, hs, add_le_add_left (hk (j + 1)) _⟩
    rw [detDualEquiv_realCoords, detDualEquiv_realCoords] at hpos
    have h₀ : 0 ≤ b.detDualEquiv (r(j)) (r(k)) := by exact_mod_cast hpos.1
    have h₁ : 0 ≤ b.detDualEquiv (r(k)) (r(j + 1)) := by exact_mod_cast hpos.2
    obtain ⟨σ, hp, hq⟩ := (hu j).2
    have hreg := (isRegular_iff.mp hΦ) _ σ.property
    have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    have hne' : u j ≠ u (j + 1) := by
      intro he
      simp only [he, b.detDualEquiv_self] at hd
      contradiction
    obtain ⟨c, hc₀, hc₁⟩ := exists_basis_of_ray_ne_of_le hreg hN hne' hp hq
    have hx : r(k) = c.repr (r(k)) 0 • r(j) + c.repr (r(k)) 1 • r(j + 1) := by
      simpa only [Fin.sum_univ_two, hc₀, hc₁] using (c.sum_repr (r(k))).symm
    have hh₀ : 0 ≤ c.repr (r(k)) 0 := by
      simpa only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, hd,
        b.detDualEquiv_self, smul_zero, Int.smul_one_eq_cast, Int.cast_id, add_zero]
        using (hx ▸ h₁ : 0 ≤ b.detDualEquiv
          (c.repr (r(k)) 0 • r(j) + c.repr (r(k)) 1 • r(j + 1)) (r(j + 1)))
    have hh₁ : 0 ≤ c.repr (r(k)) 1 := by
      rw [hx] at h₀
      simpa only [map_add, map_zsmul, hd, b.detDualEquiv_self, smul_zero, Int.smul_one_eq_cast,
        Int.cast_id, zero_add] using h₀
    have hmem : (u k).toCone ≤ σ := by
      rw [Ray.toCone_le_iff, hx, map_add, map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
        ← Int.cast_smul_eq_zsmul ℝ]
      exact σ.val.add_mem (σ.val.smul_mem (by positivity) (((u j).toCone_le_iff σ).mp hp))
        (σ.val.smul_mem (by positivity) (((u (j + 1)).toCone_le_iff σ).mp hq))
    have hjk := (ray_eq_or_eq_of_le hreg hN hne' hp hq hmem).resolve_right
      (u.injective.ne hne.symm)
    have he := hk (j + 1)
    rw [u.injective hjk] at he
    change polarAngle (z(j)) < polarAngle (z(j + 1))
    change polarAngle (z(j)) ≤ polarAngle (z(j + 1)) at he
    linarith [Real.pi_pos]
  · exact sub_pos.mp step.1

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
    refine chargeNorm_congr b _ _ _ fun j l _ ↦ ?_
    simp only [Function.comp_apply, he]
    exact hA.lt_iff_lt (ZMod.val_lt _) (ZMod.val_lt _)
  · intro j l _
    have hj := (u.symm (s j)).val_lt
    have hl := (u.symm (s l)).val_lt
    simp only [q, ZMod.val_sub_eq_ite]
    have hb := k.val_lt
    split_ifs <;> omega

end TauCeti.Toric.Fan
