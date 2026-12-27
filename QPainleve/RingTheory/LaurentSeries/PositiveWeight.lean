/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import TauCeti.Algebra.Order.Floor.BigOperators
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.RingTheory.LaurentSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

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

private theorem carry (a : ℤ) (i : ZMod m) (t : ℕ) :
    (i.val + (↑(t + 1 : ℕ) : ℤ) * a) / (m : ℤ) =
    (i.val + (t : ℤ) * a) / (m : ℤ) +
      (a + (i + t * (a : ZMod m)).val) / (m : ℤ) := by
  let s := (i.val : ℤ) + t * a
  have he : ((i + t * (a : ZMod m)).val : ℤ) = s % m := by
    rw [← ZMod.val_intCast]
    simp [s]
  rw [he, add_comm _ (_ / _), ← Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m))]
  congr 1
  push_cast
  rw [add_assoc, Int.emod_add_mul_ediv]
  unfold s
  ring

private theorem orbit_prod (ha : IsUnit (a : ZMod m)) (i : ZMod m) (u : ZMod m → Rˣ) :
    ∏ t ∈ range m, u (i + t * (a : ZMod m)) = ∏ j, u j := by
  let e := ha.unit.mulRight.trans (Equiv.addLeft i)
  rw [← ZMod.prod_val_eq_prod_range (n := m) (fun t ↦ u (i + t * (a : ZMod m)))]
  simpa [e] using Equiv.prod_comp e u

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
        rw [carry, carry]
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
  simpa only [ZMod.natCast_self, zero_mul, add_zero, hm, hs, orbit_prod ha] using h m

end Orbit

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {a : ℤ}

private theorem bijective_of_diagonal {ι : Type*} (w : ι → ℚ) (c : ℚ)
    (F : Module.End R (weightedLattice R R w c)) (d : ι → ℤ → R)
    (hF : ∀ (x : weightedLattice R R w c) i k,
      ((F x).val i).coeff k = d i k * (x.val i).coeff k)
    (hd : ∀ i (k : ℤ), c ≤ (k : ℚ) + w i → IsUnit (d i k)) :
    Function.Bijective F := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    apply HahnSeries.ext
    funext k
    rcases lt_or_ge (k + w i) c with hk | hk
    · rw [(mem_weightedLattice_iff ..).mp x.property i k hk,
        (mem_weightedLattice_iff ..).mp y.property i k hk]
    apply (hd i k hk).mul_right_inj.mp
    rw [← hF, ← hF, he]
  · intro y
    let x (i : ι) : R⸨X⸩ :=
      ⟨fun k ↦ (Ring.inverse (d i k)) * (y.val i).coeff k,
        (y.val i).isPWO_support.mono fun k hk hy ↦ hk (by simp [hy])⟩
    have hx : x ∈ weightedLattice R R w c := by
      rw [mem_weightedLattice_iff]
      intro i k hk
      simp [x, (mem_weightedLattice_iff ..).mp y.property i k hk]
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    funext i
    apply HahnSeries.ext
    funext k
    rw [hF]
    change d i k * (Ring.inverse (d i k) * (y.val i).coeff k) = _
    rcases lt_or_ge (k + w i) c with hk | hk
    · simp [(mem_weightedLattice_iff ..).mp y.property i k hk]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hd i k hk), one_mul]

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
    apply bijective_of_diagonal (cyclicWeight m m) c _
      (fun p k ↦ ↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ ((m : ℤ) * k + p.1.val - p.2.val)) - (1 : R))
    · rintro x ⟨i, j⟩ k
      rw [show A ^ m = _ from Module.End.pow_restrict m ht]
      simp only [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, coeff_sub,
        LinearMap.coe_restrict_apply, T,
        coeff_cyclicBlockShift_pow_rank ha, one_apply_eq_self, sub_mul, one_mul]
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
  refine ⟨fun x hx ↦ L.sub_mem hx (ht x hx), ?_, ?_⟩
  · intro x hx y hy he
    exact congrArg Subtype.val (hc.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext he))
  · intro y hy
    obtain ⟨x, hx⟩ := hc.2 ⟨y, hy⟩
    exact ⟨x, x.property, congrArg Subtype.val hx⟩

variable {n l : ℕ} [NeZero n]

open Matrix

omit [NeZero m] in
/-- Two matrices of weights at least `c` and `d` have product of weight at least
`c + d`, with no restriction on the intermediate rank. -/
theorem mul_mem_cyclicMatrixLattice {S : Type*} [Semiring S] {c d : ℚ}
    {X : Matrix (ZMod m) (ZMod n) S⸨X⸩} {Y : Matrix (ZMod n) (ZMod l) S⸨X⸩}
    (hx : X ∈ cyclicMatrixLattice S S m n c) (hy : Y ∈ cyclicMatrixLattice S S n l d) :
    X * Y ∈ cyclicMatrixLattice S S m l (c + d) := by
  rw [mem_cyclicMatrixLattice_iff] at hx hy ⊢
  intro i j k hk
  rw [Matrix.mul_apply, coeff_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨r, s⟩ hrs
  obtain ⟨_, _, he⟩ := Finset.mem_antidiagonal.mp hrs
  change r + s = k at he
  rw [← he, Int.cast_add] at hk
  by_cases hr : (r : ℚ) + (i.val / (m : ℚ) - t.val / (n : ℚ)) < c
  · rw [hx i t r hr, zero_mul]
  · rw [hy t j s (by linarith), mul_zero]

/-- For a primitive slope, non-resonance at positive integral weights suffices for
either weight convention. The dilation may be one for distinct monodromies. -/
theorem bijOn_one_sub_cyclicBlockShift_of_pos (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ)
    (h : ∀ d : ℤ, 0 < d → IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R)))
    {c : ℚ} (hc : 0 < c) :
    let T := cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)
    let L := weightedLattice R R (cyclicWeight m m) c
    Set.BijOn (fun x ↦ x - T x) L L := by
  apply bijOn_one_sub_cyclicBlockShift_of_isUnit ha u v q c
  intro d hd
  apply h
  have hm : 0 < (m : ℚ) := by exact_mod_cast NeZero.pos m
  exact_mod_cast (mul_pos hm hc).trans_le hd

/-- For distinct slopes the inverse difference is bijective with the opposite cutoff
shift. Its inverse therefore preserves each input weight bound. -/
theorem bijOn_symm_sub_cyclicBlockShift_of_ne (a b : ℤ)
    (u q : ZMod m × ZMod n → Rˣ) (hne : (a : ℚ) / m ≠ (b : ℚ) / n) (c : ℚ) :
    Set.BijOn (fun y ↦ (cyclicBlockShift a b u q).symm y - y)
      (weightedLattice R R (cyclicWeight m n) c)
      (weightedLattice R R (cyclicWeight m n)
        (c + min 0 ((b : ℚ) / n - (a : ℚ) / m))) := by
  let δ := (a : ℚ) / m - (b : ℚ) / n
  have ht := bijOn_cyclicBlockShift a b u q (c - δ)
  rw [show c - δ + ((a : ℚ) / m - (b : ℚ) / n) = c from sub_add_cancel c δ] at ht
  have ht' := Set.BijOn.equiv_symm (e := (cyclicBlockShift a b u q).toEquiv) ht
  have hb := (bijOn_one_sub_cyclicBlockShift a b u q hne (c - δ)).comp ht'
  have hd : c - δ + min 0 δ = c + min 0 ((b : ℚ) / n - (a : ℚ) / m) := by
    unfold δ
    rw [add_min, add_min, sub_add_cancel, add_zero, add_zero, min_comm, sub_eq_add_neg, neg_sub]
  rw [hd] at hb
  exact hb.congr fun y _ ↦ by simp

/-- Positive-weight inverse difference for equal primitive slopes. -/
theorem bijOn_symm_sub_cyclicBlockShift_of_pos (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ)
    (h : ∀ d : ℤ, 0 < d → IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R)))
    {c : ℚ} (hc : 0 < c) :
    let T := cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)
    let L := weightedLattice R R (cyclicWeight m m) c
    Set.BijOn (fun x ↦ T.symm x - x) L L := by
  intro T L
  have ht := bijOn_cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) c
  rw [sub_self, add_zero] at ht
  have ht' := Set.BijOn.equiv_symm (e := T.toEquiv) ht
  exact ((bijOn_one_sub_cyclicBlockShift_of_pos ha u v q h hc).comp ht').congr
    fun y _ ↦ by simp [T]

omit [NeZero m] [NeZero n] in
/-- The two weight conventions shift the same filtration by a constant. For
`ν = 0,1` this converts the roadmap cutoff to the usual cyclic lattice cutoff. -/
theorem mem_cyclicMatrixLattice_offset_iff {S : Type*} [Semiring S] (ν c : ℚ)
    (X : Matrix (ZMod m) (ZMod n) S⸨X⸩) :
    X ∈ cyclicMatrixLattice S S m n (c + (ν / n - ν / m)) ↔
      ∀ i j (k : ℤ), (k : ℚ) + ((i.val + ν) / m - (j.val + ν) / n) < c →
        (X i j).coeff k = 0 := by
  rw [mem_cyclicMatrixLattice_iff]
  simp only [add_div]
  constructor <;> intro hx i j k hk <;> apply hx i j k <;> linarith

/-- A common right-hand side has a unique solution satisfying both cutoffs.
In particular the inverses obtained from either convention coincide there. -/
theorem existsUnique_sub_of_two_weights
    {V : Type*} [AddCommGroup V] {T : V → V} {L : ℚ → Set V} (hL : Antitone L)
    {c d δ : ℚ} (hc : Set.BijOn (fun x ↦ x - T x) (L c) (L (c + δ)))
    (hd : Set.BijOn (fun x ↦ x - T x) (L d) (L (d + δ)))
    {y : V} (hy : y ∈ L (c + δ)) (hy' : y ∈ L (d + δ)) :
    ∃! x, x ∈ L c ∧ x ∈ L d ∧ x - T x = y := by
  obtain ⟨x, hx, hx'⟩ := hc.surjOn hy
  obtain ⟨z, hz, hz'⟩ := hd.surjOn hy'
  have he : x = z := by
    rcases le_total c d with h | h
    · exact hc.injOn hx (hL h hz) (hx'.trans hz'.symm)
    · exact hd.injOn (hL h hx) hz (hx'.trans hz'.symm)
  subst z
  exact ⟨x, ⟨hx, hz, hx'⟩, fun w hw ↦ hc.injOn hw.1 hx (hw.2.2.trans hx'.symm)⟩

end TauCeti.LaurentSeries
