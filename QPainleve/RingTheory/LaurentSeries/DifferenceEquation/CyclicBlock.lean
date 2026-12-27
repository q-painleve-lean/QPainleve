/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
public import QPainleve.Data.Set.Function
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock

/-!
# Weighted matrix estimates and inverse shifts of cyclic blocks

Twisted conjugation on matrices transports the filtration by the slope gap.
-/

public section

open scoped LaurentSeries
open HahnSeries Matrix

namespace TauCeti.LaurentSeries

section Semiring

variable {R : Type*} [CommSemiring R] {m n l : ℕ} [NeZero m] [NeZero n]

omit [NeZero m] [NeZero n] in
/-- A rectangular product adds the weight cutoffs. The intermediate offset
cancels even when the row and column offsets are arbitrary. -/
theorem mul_mem_weightedLattice {S ι κ μ : Type*} [Semiring S] [Fintype κ]
    (u : ι → ℚ) (v : κ → ℚ) (w : μ → ℚ) {c d : ℚ}
    {X : Matrix ι κ S⸨X⸩} {Y : Matrix κ μ S⸨X⸩}
    (hx : Function.uncurry X ∈ weightedLattice S S (fun p ↦ u p.1 - v p.2) c)
    (hy : Function.uncurry Y ∈ weightedLattice S S (fun p ↦ v p.1 - w p.2) d) :
    Function.uncurry (X * Y) ∈ weightedLattice S S (fun p ↦ u p.1 - w p.2) (c + d) := by
  simp only [mem_weightedLattice_iff_forall_mem_lattice] at hx hy ⊢
  rintro ⟨i, j⟩
  simp only [Function.uncurry, Matrix.mul_apply]
  apply Submodule.sum_mem
  intro t _
  apply lattice_antitone _ (mul_mem_lattice (hx (i, t)) (hy (t, j)))
  rw [show c + d - (u i - w j) = (c - (u i - v t)) + (d - (v t - w j)) by abel]
  exact Int.ceil_add_le ..

omit [NeZero m] in
/-- Two matrices of weights at least `c` and `d` have product of weight at least
`c + d`, with no restriction on the intermediate rank. -/
theorem mul_mem_cyclicMatrixLattice {S : Type*} [Semiring S] {c d : ℚ}
    {X : Matrix (ZMod m) (ZMod n) S⸨X⸩} {Y : Matrix (ZMod n) (ZMod l) S⸨X⸩}
    (hx : X ∈ cyclicMatrixLattice S S m n c) (hy : Y ∈ cyclicMatrixLattice S S n l d) :
    X * Y ∈ cyclicMatrixLattice S S m l (c + d) := by
  rw [mem_cyclicMatrixLattice_iff_uncurry] at hx hy ⊢
  have hw (i j : ℕ) : cyclicWeight i j =
      fun p ↦ (p.1.val : ℚ) / i - (p.2.val : ℚ) / j := funext (cyclicWeight_apply i j)
  rw [hw] at hx hy ⊢
  exact mul_mem_weightedLattice (X := X) (Y := Y) (fun i : ZMod m ↦ (i.val : ℚ) / m)
    (fun j : ZMod n ↦ (j.val : ℚ) / n) (fun k : ZMod l ↦ (k.val : ℚ) / l) hx hy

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

omit [NeZero m] [NeZero n] in
/-- The matrix action is the array shift in curried coordinates. -/
theorem cyclicMatrixShift_def (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ) :
    let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod n)
    cyclicMatrixShift a b u v q = e.symm.trans
      ((cyclicBlockShift a b (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)).trans e) := (rfl)

end Semiring

variable {R : Type*} [CommRing R] {m n : ℕ} [NeZero m] [NeZero n]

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
/-- Transfer a filtered bijection from arrays to matrices. -/
theorem bijOn_matrix_of_block {c d : ℚ}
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

/-- Twisted conjugation is a filtered equivalence of degree equal to
the difference of the two slopes. -/
theorem bijOn_cyclicMatrixShift (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ) (c : ℚ) :
    Set.BijOn (cyclicMatrixShift a b u v q) (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + ((a : ℚ) / m - (b : ℚ) / n))) :=
  bijOn_matrix_of_block (bijOn_cyclicBlockShift a b (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) c)

/-- Inverting twisted conjugation removes the source and target monomial
factors before undoing the dilation. -/
@[simp] theorem cyclicMatrixShift_symm_apply (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ)
    (X : Matrix (ZMod m) (ZMod n) R⸨X⸩) :
    (cyclicMatrixShift a b u v q).symm X =
      ((cyclicMonomialMatrix a u)⁻¹ * X * cyclicMonomialMatrix b v).map (rescale q⁻¹) := by
  apply (cyclicMatrixShift a b u v q).injective
  rw [LinearEquiv.apply_symm_apply, cyclicMatrixShift_apply, Matrix.map_map]
  have hr : (rescale q) ∘ (rescale q⁻¹) = id := by
    ext x k
    simp
  rw [hr, Matrix.map_id, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cyclicMonomialMatrix b v)),
    Matrix.mul_nonsing_inv_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cyclicMonomialMatrix a u))]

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
  have hb := Set.BijOn.symm_sub_of_sub (e := (cyclicBlockShift a b u q).toEquiv) ht
    (bijOn_one_sub_cyclicBlockShift a b u q hne (c - δ))
  have hd : c - δ + min 0 δ = c + min 0 ((b : ℚ) / n - (a : ℚ) / m) := by
    unfold δ
    rw [add_min, add_min, sub_add_cancel, add_zero, add_zero, min_comm, sub_eq_add_neg, neg_sub]
  rw [hd] at hb
  exact hb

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

end TauCeti.LaurentSeries
