/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.PrimitivePair
import QPainleve.Data.ZMod.Units
import TauCeti.LinearAlgebra.End.CyclicNorm

/-!
# Detecting resonance by one coefficient on a primitive orbit

For equal slopes a right hand side supported at a single position is a
test for invertibility of the monodromy difference. Even unrestricted
Laurent solutions for these tests force the full product condition.
-/

public section

open scoped LaurentSeries
open HahnSeries Matrix

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {a : ℤ}

private theorem pow_eq_at_of_sub_eq_single (ha : IsUnit (a : ZMod m))
    (u q : ZMod m × ZMod m → Rˣ) (x : ZMod m × ZMod m → R⸨X⸩)
    (i j : ZMod m) (y : R⸨X⸩)
    (h : x - cyclicBlockShift a a u q x = Pi.single (i, j) y) :
    ((cyclicBlockShift a a u q).toLinearMap ^ m) x (i, j) =
      cyclicBlockShift a a u q x (i, j) := by
  let T := (cyclicBlockShift a a u q).toLinearMap
  let z (r : ℕ) := (i + r * (a : ZMod m), j + r * (a : ZMod m))
  have hs (r : ℕ) (hr : 0 < r) (hrm : r ≤ m) : (T ^ r) x (z r) = T x (z r) := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases h0 : r = 0
      · simp [h0]
      have hn : z r ≠ (i, j) := by
        intro he
        have hv : (r : ZMod m) * a = 0 := by
          simpa [z] using congrArg Prod.fst he
        have hdiv := (ZMod.natCast_eq_zero_iff r m).mp
          (ha.mul_left_inj.mp (hv.trans (zero_mul _).symm))
        exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hdiv
      have hh := congrFun h (z r)
      rw [Pi.sub_apply, Pi.single_eq_of_ne hn, sub_eq_zero] at hh
      have hprev : (T ^ r) x (z r) = x (z r) := (ih (by omega) (by omega)).trans hh.symm
      rw [pow_succ', mul_apply_eq_comp]
      simp only [z, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
        T, LinearEquiv.coe_toLinearMap, cyclicBlockShift_apply_add] at hprev ⊢
      rw [hprev]
  simpa [z, T] using hs m (NeZero.pos m) le_rfl

/-- If the forcing term is confined to one position, the multiplier defect
divides each of its coefficients, with no bound assumed on the solution. -/
private theorem dvd_coeff_of_sub_cyclicBlockShift_eq_single (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ) {x : ZMod m × ZMod m → R⸨X⸩}
    {i j : ZMod m} {y : R⸨X⸩}
    (h : x - cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) x =
      Pi.single (i, j) y) (k : ℤ) :
    (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ ((m : ℤ) * k + i.val - j.val)) - (1 : R)) ∣
      y.coeff k := by
  have he := congrFun h (i, j)
  rw [Pi.sub_apply, Pi.single_eq_same, ← pow_eq_at_of_sub_eq_single ha _ _ _ _ _ _ h] at he
  refine ⟨-(x (i, j)).coeff k, ?_⟩
  rw [← he, coeff_sub, coeff_cyclicBlockShift_pow_rank ha, mul_neg, sub_mul, one_mul, neg_sub]

/-- For a Laurent input supported in a single entry, the coefficient
divisibilities are also sufficient. This works over rings with zero divisors,
where a nonunit obstruction can still allow some nonzero inputs. -/
theorem single_mem_range_sub_cyclicBlockShift_iff (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ) (i j : ZMod m) (y : R⸨X⸩) :
    Pi.single (i, j) y ∈ Set.range (fun x ↦ x - cyclicBlockShift a a
      (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) x) ↔
      ∀ k : ℤ, (↑((∏ h, u h) * (∏ h, v h)⁻¹ *
        q ^ ((m : ℤ) * k + i.val - j.val)) - (1 : R)) ∣ y.coeff k := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    exact dvd_coeff_of_sub_cyclicBlockShift_eq_single ha u v q hx
  · intro hd
    choose z hz using hd
    let w : R⸨X⸩ :=
      ⟨fun k ↦ if y.coeff k = 0 then 0 else -z k,
        y.isPWO_support.mono fun k hk h ↦ hk (by simp [h])⟩
    let T := (cyclicBlockShift a a (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)).toLinearMap
    let b : ZMod m × ZMod m → R⸨X⸩ := Pi.single (i, j) w
    refine ⟨∑ r ∈ Finset.range m, (T ^ r) b,
      (Module.End.one_sub_apply_sum_pow_apply T m b).trans ?_⟩
    funext p
    rcases p with ⟨s, t⟩
    apply HahnSeries.ext
    funext k
    rw [Pi.sub_apply, coeff_sub, coeff_cyclicBlockShift_pow_rank ha]
    by_cases h : (s, t) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [show b (s, t) = w from Pi.single_eq_same _ _, Pi.single_eq_same]
      by_cases hy : y.coeff k = 0
      · simp [w, hy]
      · simp only [w, ite_eq_right hy, mul_neg, sub_neg_eq_add]
        rw [add_comm, ← sub_eq_add_neg, hz k, sub_mul, one_mul]
    · simp [b, Pi.single_eq_of_ne h]

/-- Every allowed integral weight is realized by a single Laurent coefficient
in column zero. Solvability for all such inputs forces nonresonance. -/
private theorem isUnit_of_single_mem_range_sub_cyclicBlockShift (ha : IsUnit (a : ZMod m))
    (u v : ZMod m → Rˣ) (q : Rˣ) (d : ℤ)
    (h : Pi.single ((d : ZMod m), (0 : ZMod m)) (single (d / m) (1 : R)) ∈
      Set.range (fun x ↦ x - cyclicBlockShift a a
        (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) x)) :
    IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R)) := by
  have hd := (single_mem_range_sub_cyclicBlockShift_iff ha u v q _ _ _).mp h (d / m)
  rw [ZMod.val_zero, Nat.cast_zero, sub_zero, ZMod.val_intCast, add_comm,
    Int.emod_add_mul_ediv, coeff_single_same] at hd
  exact isUnit_of_dvd_one hd

variable {n : ℕ} [NeZero n] {b : ℤ} {u : ZMod m → Rˣ} {v : ZMod n → Rˣ} {q : Rˣ}
    {c : ℚ} (ha : IsUnit (a : ZMod m)) (hb : IsUnit (b : ZMod n))

include ha hb

/-- The nonresonance test is necessary even if all that is required is an
unrestricted Laurent solution for every input of weight at least c. -/
theorem fullProductCondition_of_subset_range_sub
    (hs : (cyclicMatrixLattice R R m n c : Set _) ⊆
      Set.range (fun X ↦ X - cyclicMatrixShift a b u v q X)) :
    FullProductCondition a b u v q c := by
  rw [fullProductCondition_iff]
  intro he d hd
  obtain ⟨rfl, rfl⟩ := ZMod.eq_of_div_eq_of_isUnit ha hb he
  let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod m)
  let y : ZMod m × ZMod m → R⸨X⸩ := Pi.single ((d : ZMod m), (0 : ZMod m)) (single (d / m) (1 : R))
  have hy : e y ∈ cyclicMatrixLattice R R m m c := by
    rw [mem_cyclicMatrixLattice_iff_uncurry, mem_weightedLattice_iff_forall_mem_lattice]
    have hu : Function.uncurry (e y) = y := by
      rw [← curryMatrixLinearEquiv_symm_apply (S := R), e.symm_apply_apply]
    rw [hu]
    have hm : 0 < (m : ℚ) := by exact_mod_cast NeZero.pos m
    have heq : ((d : ZMod m).val : ℚ) + m * ((d / (m : ℤ) : ℤ) : ℚ) = d := by
      exact_mod_cast (show (((d : ZMod m).val : ℤ)) + m * (d / m) = d by
        rw [ZMod.val_intCast, Int.emod_add_mul_ediv])
    have hsingle : y ∈ Submodule.pi Set.univ
        (fun p ↦ lattice R R ⌈c - cyclicWeight m m p⌉) := by
      refine Submodule.le_comap_single_pi _ (single_mem_lattice ?_ _)
      rw [Int.ceil_le, cyclicWeight_apply, ZMod.val_zero, Nat.cast_zero, zero_div, sub_zero]
      field_simp
      linarith
    exact fun p ↦ hsingle p trivial
  obtain ⟨X, hX⟩ := hs hy
  refine isUnit_of_single_mem_range_sub_cyclicBlockShift ha u v q d ⟨e.symm X, ?_⟩
  apply e.injective
  rw [map_sub, e.apply_symm_apply, ← cyclicMatrixShift_eq_curry]
  exact hX

/-- For primitive shifts the product condition is equivalent to
the sharp filtered bijection of the forward difference. -/
theorem bijOn_sub_cyclicMatrixShift_iff :
    Set.BijOn (fun X ↦ X - cyclicMatrixShift a b u v q X)
      (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n))) ↔
      FullProductCondition a b u v q c := by
  refine ⟨fun h ↦ fullProductCondition_of_subset_range_sub ha hb fun Y hy ↦ ?_,
    fun h ↦ h.bijOn_sub ha hb⟩
  obtain ⟨X, _, he⟩ := h.surjOn (cyclicMatrixLattice_antitone R
    (add_le_of_nonpos_right (min_le_left _ _)) hy)
  exact ⟨X, he⟩

/-- The same obstruction detects bijectivity of the reverse difference,
with its own slope loss in the target. -/
theorem bijOn_symm_sub_cyclicMatrixShift_iff :
    Set.BijOn (fun X ↦ (cyclicMatrixShift a b u v q).symm X - X)
      (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + min 0 ((b : ℚ) / n - (a : ℚ) / m))) ↔
      FullProductCondition a b u v q c := by
  refine ⟨fun h ↦ fullProductCondition_of_subset_range_sub ha hb fun Y hy ↦ ?_,
    fun h ↦ h.bijOn_symm_sub ha hb⟩
  obtain ⟨X, _, he⟩ := h.surjOn (cyclicMatrixLattice_antitone R
    (add_le_of_nonpos_right (min_le_left _ _)) hy)
  exact ⟨(cyclicMatrixShift a b u v q).symm X, by simpa using he⟩

end TauCeti.LaurentSeries
