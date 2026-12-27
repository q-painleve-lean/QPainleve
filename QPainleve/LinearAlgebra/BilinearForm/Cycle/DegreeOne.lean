/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Shortest
public import QPainleve.LinearAlgebra.BilinearForm.Characteristic
import TauCeti.Data.ZMod.Torsor

/-! # Degree-one representatives modulo a null cycle -/

public section

open TauCeti Submodule

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M}
  {n : ℕ} [NeZero n] {D : ZMod n → M} (h : B.HasCyclePairings D)
  (hd : ∀ i, B (D i) (∑ j, D j) = 0)

include h hd

private theorem boundary_pairing (a : ZMod n → ℤ) (i : ZMod n) :
    B (D i) (∑ j, a j • D j) = a (i + 1) - a i - (a i - a (i - 1)) := by
  have he := h.pairing_sum_smul (fun _ ↦ 1) i
  simp only [one_smul, hd, mul_one] at he
  rw [h.pairing_sum_smul]
  rw [show B (D i) (D i) + cyclicLaplacian n ℤ i i = 0 by omega, zero_mul]
  omega

/-- A multidegree is obtained from the boundary precisely when both its
total and its cyclic weighted residue vanish. -/
theorem HasCyclePairings.exists_mem_span_pairing_iff (v : ZMod n → ℤ) :
    (∃ z ∈ span ℤ (Set.range D), ∀ i, B (D i) z = v i) ↔
      (∑ i, v i) = 0 ∧ (∑ i, i * (v i : ZMod n)) = 0 := by
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hz
    let b (i : ZMod n) := a (i + 1) - a i
    have hv (i : ZMod n) : v i = b i - b (i - 1) := by
      rw [← he, boundary_pairing h hd]
      simp [b]
    have hb : ∑ i, b i = 0 := by
      simp only [b, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) a)
    constructor
    · simp only [hv, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.subRight 1) b).symm
    · have heq := sum_mul_sub_shift (fun i ↦ -(b i : ZMod n)) 1
      simpa only [hv, Int.cast_sub, neg_sub_neg, Finset.sum_neg_distrib,
        ← Int.cast_sum, hb, Int.cast_zero, neg_zero, mul_zero] using heq
  · rintro ⟨hs, hw⟩
    obtain ⟨b, hb, hv⟩ := exists_sum_eq_zero_and_sub_sub_one_eq v hs hw
    obtain ⟨a, ha⟩ := exists_forall_vadd_one_eq_add (n := n) hb
    have hdiff (i : ZMod n) : a (i + 1) - a i = b i := by
      rw [add_comm, ← vadd_eq_add, ha, add_sub_cancel_left]
    refine ⟨_, (mem_span_range_iff_exists_fun ℤ).mpr ⟨a, rfl⟩, fun i ↦ ?_⟩
    have he := hdiff (i - 1)
    rw [sub_add_cancel] at he
    rw [boundary_pairing h hd, hdiff, he, hv]

variable (hs : B.IsSymm) (hc : B.IsCharacteristic (∑ i, D i))

include hs hc in
/-- In a degree-one coset there is a unique representative of square minus
one meeting just the component indexed by the weighted residue. -/
theorem HasCyclePairings.existsUnique_degree_one_at_residue (x : M) (hx : B (∑ i, D i) x = 1) :
    let j := ∑ i, i * (B (D i) x : ZMod n)
    ∃! E : M, E - x ∈ span ℤ (Set.range D) ∧ B E E = -1 ∧
      ∀ i, B (D i) E = if i = j then 1 else 0 := by
  intro j
  let v (i : ZMod n) := (if i = j then 1 else 0) - B (D i) x
  obtain ⟨z, hz, hz'⟩ := (h.exists_mem_span_pairing_iff hd v).mpr (by
    constructor
    · simp [v, Finset.sum_sub_distrib, ← LinearMap.sum_apply, ← map_sum, hx]
    · simp [v, Int.cast_ite, mul_sub, Finset.sum_sub_distrib, j])
  let y := x + z
  have hy (i : ZMod n) : B (D i) y = if i = j then 1 else 0 := by
    rw [show y = x + z from rfl, map_add, hz']
    simp [v]
  have hy' : B (∑ i, D i) y = 1 := by simp [map_sum, LinearMap.sum_apply, hy]
  have hδ : B (∑ i, D i) (∑ i, D i) = 0 := by
    simp only [map_sum B, LinearMap.sum_apply, hd, Finset.sum_const_zero]
  obtain ⟨k, hk, hu⟩ := hc.existsUnique_add_smul_self_eq_neg_one hs hδ hy'
  refine ⟨y + k • ∑ i, D i, ⟨?_, hk, ?_⟩, ?_⟩
  · rw [add_sub_right_comm, show y - x = z from add_sub_cancel_left x z]
    exact add_mem hz (smul_mem _ _ (sum_mem fun i _ ↦ subset_span (Set.mem_range_self i)))
  · intro i
    simp [hy, hd]
  · rintro w ⟨hw, hw', hw''⟩
    have hm : w - y ∈ span ℤ (Set.range D) := by
      rw [show y = x + z from rfl, ← sub_sub]
      exact sub_mem hw hz
    have hz0 : B (w - y) (w - y) = 0 := by
      obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℤ).mp hm
      nth_rw 1 [← ha]
      simp [map_sum, LinearMap.sum_apply, hw'', hy]
    obtain ⟨l, hl⟩ := h.exists_smul_of_self_eq_zero hd hm hz0
    rw [sub_eq_iff_eq_add'] at hl
    subst w
    rw [hu l hw']

/-- The component index is forced by the coset. -/
theorem HasCyclePairings.eq_residue_of_sub_mem_span {x E : M} {j : ZMod n}
    (hz : E - x ∈ span ℤ (Set.range D))
    (he : ∀ i, B (D i) E = if i = j then 1 else 0) :
    j = ∑ i, i * (B (D i) x : ZMod n) := by
  have hw := ((h.exists_mem_span_pairing_iff hd (fun i ↦ B (D i) (E - x))).mp
    ⟨_, hz, fun _ ↦ rfl⟩).2
  simpa [he, Int.cast_ite, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hw

include hs hc in
/-- Each degree-one coset has exactly one representative with square minus
one and nonnegative integral multidegree. -/
theorem HasCyclePairings.existsUnique_degree_one (x : M) (hx : B (∑ i, D i) x = 1) :
    ∃! E : M, E - x ∈ span ℤ (Set.range D) ∧ B E E = -1 ∧ ∀ i, 0 ≤ B (D i) E := by
  obtain ⟨E, ⟨he, he', he''⟩, hu⟩ := h.existsUnique_degree_one_at_residue hd hs hc x hx
  refine ⟨E, ⟨he, he', fun i ↦ by rw [he'']; split <;> decide⟩, ?_⟩
  rintro y ⟨hy, hy', hy''⟩
  have heq : ∑ i, B (D i) y = 1 := by
    have hz := ((h.exists_mem_span_pairing_iff hd (fun i ↦ B (D i) (y - x))).mp
      ⟨_, hy, fun _ ↦ rfl⟩).1
    rw [map_sum, LinearMap.sum_apply] at hx
    simpa [Finset.sum_sub_distrib, hx, sub_eq_zero] using hz
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (heq.trans_ne one_ne_zero)
  rw [← Finset.add_sum_erase _ _ hj] at heq
  have hz := Finset.sum_nonneg (s := Finset.univ.erase j) (fun i _ ↦ hy'' i)
  have hn := hy'' j
  have hv (i : ZMod n) : B (D i) y = if i = j then 1 else 0 := by
    split
    · subst i
      omega
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ.erase j)
        (fun k _ ↦ hy'' k)).mp (by omega)
      exact hzero i (Finset.mem_erase.mpr ⟨‹_›, Finset.mem_univ _⟩)
  exact hu y ⟨hy, hy', (h.eq_residue_of_sub_mem_span hd hy hv) ▸ hv⟩

end LinearMap.BilinForm
