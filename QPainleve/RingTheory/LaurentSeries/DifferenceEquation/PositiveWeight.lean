/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import TauCeti.Algebra.Order.Floor.BigOperators
public import QPainleve.Data.Set.Function
public import QPainleve.RingTheory.LaurentSeries.WeightedLattice
import QPainleve.Data.ZMod.CyclicStep
import TauCeti.Algebra.Module.LinearMap.End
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
        rw [ZMod.add_succ_mul_ediv, ZMod.add_succ_mul_ediv]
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
  simpa only [ZMod.natCast_self, zero_mul, add_zero, hm, hs, ZMod.prod_range_add_mul ha] using h m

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
  simp only [mem_cyclicMatrixLattice_iff_uncurry, mem_weightedLattice_iff_forall_mem_lattice]
    at hx hy ⊢
  rintro ⟨i, j⟩
  simp only [Function.uncurry, Matrix.mul_apply]
  apply Submodule.sum_mem
  intro t _
  apply lattice_antitone _ (mul_mem_lattice (hx (i, t)) (hy (t, j)))
  rw [show c + d - cyclicWeight m l (i, j) =
    (c - cyclicWeight m n (i, t)) + (d - cyclicWeight n l (t, j)) by
      simp only [cyclicWeight_apply]
      abel]
  exact Int.ceil_add_le ..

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
  have ht' := Set.BijOn.equiv_symm (e := T.toEquiv) ht
  exact ((bijOn_one_sub_cyclicBlockShift_of_isUnit ha u v q c h).comp ht').congr
    fun y _ ↦ by simp [T]

omit [NeZero m] [NeZero n] in
/-- The two weight conventions shift the same filtration by a constant. For
`ν = 0,1` this converts the roadmap cutoff to the usual cyclic lattice cutoff. -/
theorem mem_cyclicMatrixLattice_offset_iff (S : Type*) [Semiring S]
    {V : Type*} [AddCommMonoid V] [Module S V] (ν c : ℚ)
    (X : Matrix (ZMod m) (ZMod n) (HahnSeries ℤ V)) :
    X ∈ cyclicMatrixLattice S V m n (c + (ν / n - ν / m)) ↔
      ∀ i j (k : ℤ), (k : ℚ) + ((i.val + ν) / m - (j.val + ν) / n) < c →
        (X i j).coeff k = 0 := by
  rw [mem_cyclicMatrixLattice_iff]
  simp only [add_div]
  constructor <;> intro hx i j k hk <;> apply hx i j k <;> linarith


/-- Twisted conjugation on the rectangular Hom block, acting by the cyclic
monomial matrices on the target and source. -/
noncomputable def cyclicMatrixShift (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ) :
    Matrix (ZMod m) (ZMod n) R⸨X⸩ ≃ₗ[R] Matrix (ZMod m) (ZMod n) R⸨X⸩ :=
  let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod n)
  e.symm.trans ((cyclicBlockShift a b (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)).trans e)

/-- Matrix formula for twisted conjugation. -/
@[simp] theorem cyclicMatrixShift_apply (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ)
    (X : Matrix (ZMod m) (ZMod n) R⸨X⸩) :
    cyclicMatrixShift a b u v q X =
      cyclicMonomialMatrix a u * X.map (rescale q) * (cyclicMonomialMatrix b v)⁻¹ := by
  simp only [cyclicMatrixShift, LinearEquiv.trans_apply, curryMatrixLinearEquiv_apply,
    curryMatrixLinearEquiv_symm_apply, of_curry_cyclicBlockShift]
  rfl

omit [NeZero m] [NeZero n] in
private theorem bijOn_matrix_of_block {c d : ℚ}
    {f : (ZMod m × ZMod n → R⸨X⸩) → (ZMod m × ZMod n → R⸨X⸩)}
    (h : Set.BijOn f
      (weightedLattice R R (cyclicWeight m n) c) (weightedLattice R R (cyclicWeight m n) d)) :
    let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod n)
    Set.BijOn (fun X ↦ e (f (e.symm X))) (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n d) := by
  intro e
  have he (z : ℚ) : Set.BijOn e.symm.toEquiv (cyclicMatrixLattice R R m n z)
      (weightedLattice R R (cyclicWeight m n) z) := by
    have hh : (cyclicMatrixLattice R R m n z : Set _) =
        e.symm ⁻¹' (weightedLattice R R (cyclicWeight m n) z : Set _) := by
      ext
      simp only [SetLike.mem_coe, Set.mem_preimage, mem_cyclicMatrixLattice_iff_uncurry, e,
        curryMatrixLinearEquiv_symm_apply]
    rw [hh]
    exact e.symm.bijective.bijOn_preimage
  exact (he d).equiv_symm.comp (h.comp (he c))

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
  simp only [cyclicMatrixShift, LinearEquiv.trans_apply, map_sub, LinearEquiv.apply_symm_apply]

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
  simp only [cyclicMatrixShift, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, map_sub, LinearEquiv.apply_symm_apply]

/-- Inverse difference on a matrix block of unequal slopes. -/
theorem bijOn_symm_sub_cyclicMatrixShift_of_ne (a b : ℤ) (u : ZMod m → Rˣ) (v : ZMod n → Rˣ)
    (q : Rˣ) (hne : (a : ℚ) / m ≠ (b : ℚ) / n) (c : ℚ) :
    Set.BijOn (fun X ↦ (cyclicMatrixShift a b u v q).symm X - X)
      (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + min 0 ((b : ℚ) / n - (a : ℚ) / m))) := by
  apply (bijOn_matrix_of_block (bijOn_symm_sub_cyclicBlockShift_of_ne a b
    (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) hne c)).congr
  intro X _
  simp only [cyclicMatrixShift, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, map_sub, LinearEquiv.apply_symm_apply]

/-- The nonresonant inverses agree wherever the right-hand side lies in both
weighted lattices. The two cutoffs may come from different coordinate conventions. -/
theorem bijOn_sub_cyclicMatrixShift_inter (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ) (c d : ℚ)
    (h : ∀ k : ℤ, (m : ℚ) * min c d ≤ k →
      IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ k) - (1 : R))) :
    let T := cyclicMatrixShift a a u v q
    let L := (cyclicMatrixLattice R R m m c : Set _) ∩ (cyclicMatrixLattice R R m m d : Set _)
    Set.BijOn (fun X ↦ X - T X) L L ∧ Set.BijOn (fun X ↦ T.symm X - X) L L := by
  intro T L
  have hp : (0 : ℚ) ≤ m := Nat.cast_nonneg _
  have hc := fun k hk ↦ h k ((mul_le_mul_of_nonneg_left (min_le_left c d) hp).trans hk)
  have hd := fun k hk ↦ h k ((mul_le_mul_of_nonneg_left (min_le_right c d) hp).trans hk)
  let ℒ := fun k ↦ (cyclicMatrixLattice R R m m k :
    Set (Matrix (ZMod m) (ZMod m) R⸨X⸩))
  have hn : ℒ c ⊆ ℒ d ∨ ℒ d ⊆ ℒ c := by
    rcases le_total d c with h | h
    · exact Or.inl (SetLike.coe_subset_coe.mpr (cyclicMatrixLattice_antitone R h))
    · exact Or.inr (SetLike.coe_subset_coe.mpr (cyclicMatrixLattice_antitone R h))
  exact ⟨(bijOn_sub_cyclicMatrixShift_of_isUnit ha u v q c hc).inter_of_subset_or_subset
    (bijOn_sub_cyclicMatrixShift_of_isUnit ha u v q d hd) hn,
    (bijOn_symm_sub_cyclicMatrixShift_of_isUnit ha u v q c hc).inter_of_subset_or_subset
      (bijOn_symm_sub_cyclicMatrixShift_of_isUnit ha u v q d hd) hn⟩

end TauCeti.LaurentSeries
