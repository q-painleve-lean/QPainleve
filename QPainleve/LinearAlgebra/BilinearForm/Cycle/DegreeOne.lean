/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Shortest
public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Moment
public import QPainleve.LinearAlgebra.BilinearForm.Characteristic
import TauCeti.Data.ZMod.Torsor
import TauCeti.Algebra.BigOperators.Ring.Int
import TauCeti.Algebra.Order.BigOperators.Group.Finset

/-! # Degree-one representatives modulo a null cycle -/

public section

open TauCeti Submodule

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M}
  {n : ℕ} [NeZero n] {D : ZMod n → M} (h : B.HasCyclePairings D)
  (hd : ∀ i, B (D i) (∑ j, D j) = 0)

include h hd

/-- A multidegree is obtained from the boundary precisely when both its
total and its cyclic weighted residue vanish. -/
theorem HasCyclePairings.exists_mem_span_pairing_iff (v : ZMod n → ℤ) :
    (∃ z ∈ span ℤ (Set.range D), ∀ i, B (D i) z = v i) ↔
      (∑ i, v i) = 0 ∧ (∑ i, i * (v i : ZMod n)) = 0 := by
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hz
    constructor
    · simp only [← he, h.boundary_pairing hd, Finset.sum_sub_distrib]
      rw [show ∑ i, a (i + 1) = ∑ i, a i from Equiv.sum_comp (Equiv.addRight 1) a,
        show ∑ i, a (i - 1) = ∑ i, a i from Equiv.sum_comp (Equiv.subRight 1) a, sub_self]
    · have hq := congrArg (h.degreeMoment hd) ((Submodule.Quotient.mk_eq_zero _).mpr hz)
      simpa only [HasCyclePairings.degreeMoment_mk, he, map_zero] using hq
  · rintro ⟨hs, hw⟩
    obtain ⟨b, hb, hv⟩ := exists_sum_eq_zero_and_sub_sub_one_eq v hs hw
    obtain ⟨a, ha⟩ := exists_forall_vadd_one_eq_add (n := n) hb
    have hdiff (i : ZMod n) : a (i + 1) - a i = b i := by
      rw [add_comm, ← vadd_eq_add, ha, add_sub_cancel_left]
    refine ⟨_, (mem_span_range_iff_exists_fun ℤ).mpr ⟨a, rfl⟩, fun i ↦ ?_⟩
    have he := hdiff (i - 1)
    rw [sub_add_cancel] at he
    rw [h.boundary_pairing hd, hdiff, he, hv]

variable (hs : B.IsSymm) (hc : B.IsCharacteristic (∑ i, D i))

include hs hc in
/-- In a degree-one coset there is a unique representative of square minus
one meeting just the component indexed by the weighted residue. -/
theorem HasCyclePairings.existsUnique_degree_one_at_residue (x : M) (hx : B (∑ i, D i) x = 1) :
    let j := h.degreeMoment hd (Submodule.Quotient.mk x)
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
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℤ).mp hm
    have hp (i : ZMod n) : B (D i) (∑ j, a j • D j) = 0 := by simp [ha, hw'', hy]
    have hl : w - y = a 0 • ∑ i, D i := by
      rw [← ha]
      simp only [h.coeff_eq_const_of_pairing_eq_zero hd a hp, Finset.smul_sum]
    generalize a 0 = l at hl
    rw [sub_eq_iff_eq_add'] at hl
    subst w
    rw [hu l hw']

/-- The component index is forced by the coset. -/
theorem HasCyclePairings.eq_residue_of_sub_mem_span {x E : M} {j : ZMod n}
    (hz : E - x ∈ span ℤ (Set.range D))
    (he : ∀ i, B (D i) E = if i = j then 1 else 0) :
    j = h.degreeMoment hd (Submodule.Quotient.mk x) := by
  rw [← (Submodule.Quotient.eq _).mpr hz, HasCyclePairings.degreeMoment_mk]
  simp [he, Int.cast_ite]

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
  obtain ⟨j, hj⟩ := Fintype.exists_eq_ite_of_sum_eq_one (f := fun i ↦ (B (D i) y).toNat)
    (by rw [← Int.toNat_sum_of_nonneg (fun i _ ↦ hy'' i), heq]; rfl)
  have hv (i : ZMod n) : B (D i) y = if i = j then 1 else 0 := by
    rw [← Int.toNat_of_nonneg (hy'' i), hj]
    split <;> rfl
  exact hu y ⟨hy, hy', (h.eq_residue_of_sub_mem_span hd hy hv) ▸ hv⟩

end LinearMap.BilinForm
