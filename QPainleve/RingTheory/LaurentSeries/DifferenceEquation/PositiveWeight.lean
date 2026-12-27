/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import TauCeti.Algebra.Order.Floor.BigOperators
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
public import QPainleve.RingTheory.LaurentSeries.WeightedLattice
import TauCeti.Data.ZMod.Torsor
import TauCeti.Data.ZMod.IntCast
import TauCeti.Algebra.Module.LinearMap.End

/-!
# Positive weights for cyclic difference blocks

For equal primitive slopes the cyclic shift has finite orbits on coefficient positions.
After one circuit its multiplier is the ratio of the two monodromies times the dilation
raised to the integral weight. Inverting the resulting diagonal difference requires only
unit differences in the permitted degrees, even over a base with zero divisors.
-/

public section

open scoped LaurentSeries
open HahnSeries Finset

namespace TauCeti.LaurentSeries

section Orbit

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m] {a : ℤ}

/-- After a full cycle the entry of degree `k` is multiplied by the monodromy ratio
times the dilation to the power `m * k + i.val - j.val`. -/
theorem coeff_cyclicBlockShift_pow_rank (ha : IsUnit (a : ZMod m)) (u v : ZMod m → Rˣ)
    (q : Rˣ) (x : ZMod m × ZMod m → R⸨X⸩) (i j : ZMod m) (k : ℤ) :
    (((cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)).toLinearMap ^ m)
      x (i, j)).coeff k =
    (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ ((m : ℤ) * k + i.val - j.val)) : R) *
      (x (i, j)).coeff k := by
  let T := (cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)).toLinearMap
  let d (t : ℕ) := k + (i.val + t * a) / (m : ℤ) - (j.val + t * a) / (m : ℤ)
  have hz (t : ZMod m) : (t.val : ℤ) / (m : ℤ) = 0 := by
    rw [← Int.natCast_ediv, Nat.div_eq_of_lt t.val_lt, Nat.cast_zero]
  have hd : d 0 = k := by
    simp only [d, Nat.cast_zero, zero_mul, add_zero, hz, sub_zero]
  have h (r : ℕ) :
      ((T ^ r) x (i + r * (a : ZMod m), j + r * (a : ZMod m))).coeff (d r) =
      (↑((∏ t ∈ range r, u (i + t * (a : ZMod m))) *
        (∏ t ∈ range r, v (j + t * (a : ZMod m)))⁻¹ *
        q ^ (∑ t ∈ range r, d t)) : R) * (x (i, j)).coeff k := by
    induction r with
    | zero => simp [hd]
    | succ r ih =>
      have he : d (r + 1) - ((a + (i + r * (a : ZMod m)).val) / (m : ℤ) -
          (a + (j + r * (a : ZMod m)).val) / (m : ℤ)) = d r := by
        unfold d
        have hcarry (z : ZMod m) :
            (z.val + (↑(r + 1 : ℕ) : ℤ) * a) / (m : ℤ) =
              (z.val + (r : ℤ) * a) / (m : ℤ) +
              (a + (z + r * (a : ZMod m)).val) / (m : ℤ) := by
          have hv := ZMod.val_add_intCast_add_mul_ediv ((r : ℤ) * a) z
          rw [Int.cast_mul, Int.cast_natCast, add_comm ((r : ℤ) * a)] at hv
          rw [add_comm _ (_ / _), ← Int.add_mul_ediv_left _ _
            (Int.natCast_ne_zero.mpr (NeZero.ne m)), add_assoc, hv]
          push_cast
          congr 1
          ring
        rw [hcarry, hcarry]
        abel
      rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        ← add_assoc]
      simp only [T, LinearEquiv.coe_toLinearMap, cyclicBlockShift_apply_add, coeff_single_mul, he,
        coeff_rescale] at ih ⊢
      rw [ih, prod_range_succ, prod_range_succ, sum_range_succ, zpow_add]
      simp only [Units.val_mul, mul_inv]
      ac_rfl
  have hs : ∑ t ∈ range m, d t = (m : ℤ) * k + i.val - j.val := by
    simp only [d, sum_sub_distrib, sum_add_distrib, Int.sum_range_add_mul_ediv ha, sum_const,
      card_range, nsmul_eq_mul]
    abel
  have hm : d m = k := by
    simp only [d, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m)),
      hz, zero_add, add_sub_cancel_right]
  have horbit (z : ZMod m) (w : ZMod m → Rˣ) :
      ∏ t ∈ range m, w (z + t * (a : ZMod m)) = ∏ j, w j := by
    let e := ha.unit.mulRight.trans (Equiv.addLeft z)
    simpa [e, Function.comp_def] using
      (TauCeti.prod_eq_prod_range_zmod_vadd (w ∘ e) (0 : ZMod m)).symm.trans
        (Equiv.prod_comp e w)
  simpa only [ZMod.natCast_self, zero_mul, add_zero, hm, hs, horbit] using h m

end Orbit

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {a : ℤ}

/-- At equal primitive slopes the formal difference is bijective on the lattice
whenever the orbit multipliers differ from one by units in its allowed weights. -/
theorem bijOn_one_sub_cyclicBlockShift_of_isUnit (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ) (c : ℚ)
    (h : ∀ d : ℤ, (m : ℚ) * c ≤ d →
      IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R))) :
    let T := cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)
    let L := weightedLattice R R (cyclicWeight m m) c
    Set.BijOn (fun x ↦ x - T x) L L := by
  intro T L
  have ht : ∀ x ∈ L, T x ∈ L := by
    intro x hx
    have hh : c + ((a : ℚ) / m - (a : ℚ) / m) = c := by simp
    have hx' :=
      (bijOn_cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) c).mapsTo hx
    rw [hh] at hx'
    exact hx'
  let A : Module.End R L := T.toLinearMap.restrict ht
  have hb : Function.Bijective ⇑(A ^ m - 1) := by
    apply bijective_weightedLattice_of_diagonal (cyclicWeight m m) c _
      (fun p k ↦ ↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ ((m : ℤ) * k + p.1.val - p.2.val)) - (1 : R))
    · rintro x ⟨i, j⟩ k
      rw [show A ^ m = _ from Module.End.pow_restrict m ht]
      simp only [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, coeff_sub,
        LinearMap.coe_restrict_apply, T,
        coeff_cyclicBlockShift_pow_rank ha, one_apply_eq_self, smul_eq_mul, sub_mul, one_mul]
    · rintro ⟨i, j⟩ k hk
      apply h
      simp only [cyclicWeight_apply] at hk
      push_cast
      have hm : 0 < (m : ℚ) := by exact_mod_cast NeZero.pos m
      field_simp at hk
      linarith
  have hc : Function.Bijective (fun x : L ↦ x - A x) := by
    simpa only [Function.comp_def, LinearMap.sub_apply, one_apply_eq_self, Equiv.neg_apply, neg_sub]
      using (Equiv.neg L).bijective.comp (A.sub_one_bijective_of_pow_sub_one_bijective hb)
  have he : Set.MapsTo (fun x ↦ x - T x) L L := fun x hx ↦ L.sub_mem hx (ht x hx)
  exact ⟨he, he.restrict_inj.mp hc.1, he.restrict_surjective_iff.mp hc.2⟩

variable {n : ℕ} [NeZero n]

/-- Inverse difference at nonresonant weights for equal primitive slopes. -/
theorem bijOn_symm_sub_cyclicBlockShift_of_isUnit (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ)
    (c : ℚ)
    (h : ∀ d : ℤ, (m : ℚ) * c ≤ d → IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R)))
    :
    let T := cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)
    let L := weightedLattice R R (cyclicWeight m m) c
    Set.BijOn (fun x ↦ T.symm x - x) L L := by
  intro T L
  have ht := bijOn_cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) c
  rw [sub_self, add_zero] at ht
  exact Set.BijOn.symm_sub_of_sub (e := T.toEquiv) ht
    (bijOn_one_sub_cyclicBlockShift_of_isUnit ha u v q c h)


/-- Non-resonant difference on a matrix block of equal primitive slope. -/
theorem bijOn_sub_cyclicMatrixShift_of_isUnit (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ) (c : ℚ)
    (h : ∀ d : ℤ, (m : ℚ) * c ≤ d →
      IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R))) :
    let L := cyclicMatrixLattice R R m m c
    Set.BijOn (fun X ↦ X - cyclicMatrixShift a a u v q X) L L := by
  intro L
  apply (bijOn_matrix_of_block (bijOn_one_sub_cyclicBlockShift_of_isUnit ha u v q c h)).congr
  intro X _
  simp only [cyclicMatrixShift, LinearEquiv.autCongr_apply_apply, map_sub,
    LinearEquiv.apply_symm_apply]

/-- Inverse difference on a matrix block of equal primitive slope. -/
theorem bijOn_symm_sub_cyclicMatrixShift_of_isUnit (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ) (c : ℚ)
    (h : ∀ d : ℤ, (m : ℚ) * c ≤ d →
      IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R))) :
    let L := cyclicMatrixLattice R R m m c
    Set.BijOn (fun X ↦ (cyclicMatrixShift a a u v q).symm X - X) L L := by
  intro L
  apply (bijOn_matrix_of_block (bijOn_symm_sub_cyclicBlockShift_of_isUnit ha u v q c h)).congr
  intro X _
  simp only [cyclicMatrixShift, ← LinearEquiv.coe_inv, ← map_inv, LinearEquiv.autCongr_apply_apply,
    map_sub, LinearEquiv.apply_symm_apply]

end TauCeti.LaurentSeries
