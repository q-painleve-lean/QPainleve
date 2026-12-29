/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
public import QPainleve.Data.Set.Function
public import QPainleve.RingTheory.LaurentSeries.WeightedLattice.Basic
public import TauCeti.Algebra.Module.Equiv.AutCongr

/-!
# Weighted matrix estimates and inverse shifts of cyclic blocks

Twisted conjugation on matrices transports the filtration by the slope gap.
-/

public section

open scoped LaurentSeries
open HahnSeries Matrix

namespace TauCeti.LaurentSeries

section

variable {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)

local notation "φ" => (HahnSeries.mapRingHom f : R⸨X⸩ →+* S⸨X⸩)
local notation "ψ" => Units.map f.toMonoidHom

/-- Scalar extension acts entrywise on the units of a cyclic block. -/
@[simp] theorem mapRingHom_cyclicMonomialMatrix {m : ℕ} [NeZero m] (a : ℤ)
    (u : ZMod m → Rˣ) :
    (cyclicMonomialMatrix a u).map φ = cyclicMonomialMatrix a (fun i ↦ ψ (u i)) := by
  apply Matrix.ext
  intro i j
  rw [map_apply, cyclicMonomialMatrix_apply, cyclicMonomialMatrix_apply]
  split
  · rw [mapRingHom_apply]
    exact HahnSeries.map_single f.toZeroHom
  · exact map_zero _

end

/-- Cyclic block lattices are weighted matrix lattices for the cyclic offsets. -/
theorem cyclicMatrixLattice_eq_weightedMatrixLattice (R V : Type*) [Semiring R]
    [AddCommMonoid V] [Module R V] (m n : ℕ) (c : ℚ) :
    cyclicMatrixLattice R V m n c = weightedMatrixLattice R V (cyclicWeight m n) c := by
  ext X
  rw [mem_cyclicMatrixLattice_iff_uncurry, mem_weightedMatrixLattice_iff_uncurry]

section Semiring

variable {R : Type*} [CommSemiring R] {m n l : ℕ}

/-- Two matrices of weights at least `c` and `d` have product of weight at least
`c + d`, with no restriction on the intermediate rank. -/
theorem mul_mem_cyclicMatrixLattice [NeZero n] {S : Type*} [Semiring S] {c d : ℚ}
    {X : Matrix (ZMod m) (ZMod n) S⸨X⸩} {Y : Matrix (ZMod n) (ZMod l) S⸨X⸩}
    (hx : X ∈ cyclicMatrixLattice S S m n c) (hy : Y ∈ cyclicMatrixLattice S S n l d) :
    X * Y ∈ cyclicMatrixLattice S S m l (c + d) := by
  rw [cyclicMatrixLattice_eq_weightedMatrixLattice] at hx hy ⊢
  exact mul_mem_weightedMatrixLattice hx hy fun _ _ _ ↦ le_of_eq (by
    simp only [cyclicWeight_apply]
    abel)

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
  e.autCongr (cyclicBlockShift a b (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q))

/-- The matrix shift in terms of the shift on arrays. -/
theorem cyclicMatrixShift_eq_curry (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ)
    (X : Matrix (ZMod m) (ZMod n) R⸨X⸩) :
    let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod n)
    cyclicMatrixShift a b u v q X =
      e ((cyclicBlockShift a b (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)) (e.symm X)) := by
  rw [cyclicMatrixShift, LinearEquiv.autCongr_apply_apply]

/-- The inverse shift in terms of the inverse shift on arrays. -/
theorem cyclicMatrixShift_symm_eq_curry (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ)
    (X : Matrix (ZMod m) (ZMod n) R⸨X⸩) :
    let e := curryMatrixLinearEquiv R (V := R⸨X⸩) (ZMod m) (ZMod n)
    (cyclicMatrixShift a b u v q).symm X =
      e ((cyclicBlockShift a b (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q)).symm (e.symm X)) := by
  rw [cyclicMatrixShift, ← LinearEquiv.coe_inv, ← map_inv, LinearEquiv.autCongr_apply_apply]
  rfl

/-- Transfer a filtered bijection from arrays to matrices. -/
theorem bijOn_matrix_of_block {S V : Type*} [Semiring S] [AddCommMonoid V] [Module S V]
    {c d : ℚ}
    {f : (ZMod m × ZMod n → HahnSeries ℤ V) → (ZMod m × ZMod n → HahnSeries ℤ V)}
    (h : Set.BijOn f
      (weightedLattice S V (cyclicWeight m n) c) (weightedLattice S V (cyclicWeight m n) d)) :
    let e := curryMatrixLinearEquiv S (V := HahnSeries ℤ V) (ZMod m) (ZMod n)
    Set.BijOn (fun X ↦ e (f (e.symm X))) (cyclicMatrixLattice S V m n c)
      (cyclicMatrixLattice S V m n d) := by
  intro e
  have he (z : ℚ) : Set.BijOn e.symm.toEquiv (cyclicMatrixLattice S V m n z)
      (weightedLattice S V (cyclicWeight m n) z) := by
    apply Equiv.bijOn
    intro X
    simp only [SetLike.mem_coe, LinearEquiv.coe_toEquiv, mem_cyclicMatrixLattice_iff_uncurry, e,
      curryMatrixLinearEquiv_symm_apply]
  exact (he d).equiv_symm.comp (h.comp (he c))

/-- Twisted conjugation is a filtered equivalence of degree equal to
the difference of the two slopes. -/
theorem bijOn_cyclicMatrixShift [NeZero m] [NeZero n] (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ) (c : ℚ) :
    Set.BijOn (cyclicMatrixShift a b u v q) (cyclicMatrixLattice R R m n c)
      (cyclicMatrixLattice R R m n (c + ((a : ℚ) / m - (b : ℚ) / n))) :=
  by
    refine (bijOn_matrix_of_block
      (bijOn_cyclicBlockShift a b (fun p ↦ u p.1 * (v p.2)⁻¹) (fun _ ↦ q) c)).congr ?_
    intro X _
    exact (cyclicMatrixShift_eq_curry a b u v q X).symm

/-- The image of the high-weight lattice under the matrix transport is the
shifted lattice, as an equality of submodules. -/
theorem map_cyclicMatrixLattice_cyclicMatrixShift [NeZero m] [NeZero n] (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ) (c : ℚ) :
    (cyclicMatrixLattice R R m n c).map (cyclicMatrixShift a b u v q).toLinearMap =
      cyclicMatrixLattice R R m n (c + ((a : ℚ) / m - (b : ℚ) / n)) := by
  apply SetLike.coe_injective
  exact (bijOn_cyclicMatrixShift a b u v q c).image_eq

/-- Summing the source and transported matrix lattices selects the smaller cutoff. -/
theorem sup_map_cyclicMatrixShift [NeZero m] [NeZero n] (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ) (c : ℚ) :
    let D := cyclicMatrixLattice R R m n c
    D ⊔ D.map (cyclicMatrixShift a b u v q).toLinearMap =
      cyclicMatrixLattice R R m n (c + min 0 ((a : ℚ) / m - (b : ℚ) / n)) := by
  dsimp only
  rw [map_cyclicMatrixLattice_cyclicMatrixShift, add_min, add_zero,
    (cyclicMatrixLattice_antitone R).map_inf]

end Semiring

variable {R : Type*} [CommRing R] {m n : ℕ} [NeZero m] [NeZero n]

/-- Matrix formula for twisted conjugation. -/
theorem cyclicMatrixShift_apply (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ)
    (X : Matrix (ZMod m) (ZMod n) R⸨X⸩) :
    cyclicMatrixShift a b u v q X =
      cyclicMonomialMatrix a u * X.map (rescale q) * (cyclicMonomialMatrix b v)⁻¹ := by
  simp only [cyclicMatrixShift_eq_curry, curryMatrixLinearEquiv_apply,
    curryMatrixLinearEquiv_symm_apply, of_curry_cyclicBlockShift]
  rfl

/-- Inverting twisted conjugation removes the source and target monomial
factors before undoing the dilation. -/
theorem cyclicMatrixShift_symm_apply (a b : ℤ)
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ)
    (X : Matrix (ZMod m) (ZMod n) R⸨X⸩) :
    (cyclicMatrixShift a b u v q).symm X =
      ((cyclicMonomialMatrix a u)⁻¹ * X * cyclicMonomialMatrix b v).map (rescale q⁻¹) := by
  apply (cyclicMatrixShift a b u v q).injective
  rw [LinearEquiv.apply_symm_apply, cyclicMatrixShift_apply, Matrix.map_map]
  have hr : (rescale q) ∘ (rescale q⁻¹) = id := by
    funext x
    simp only [Function.comp_apply, map_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, id_eq]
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
  simp only [cyclicMatrixShift_symm_eq_curry, map_sub, LinearEquiv.apply_symm_apply]

end TauCeti.LaurentSeries
