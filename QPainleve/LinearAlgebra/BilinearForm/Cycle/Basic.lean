/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.CyclicLaplacian

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Rank
import TauCeti.Data.ZMod.Torsor

/-!
# Cyclic pairings and independence in a cycle of vectors

The off-diagonal pairings in a numbered cycle control the rank even when the
self-pairings are arbitrary. The Gram matrix differs from the negative cyclic
Laplacian by a diagonal correction. Pairing with the preceding vectors gives a
unit lower triangular minor of size `n - 2` for a cycle of length `n`.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section Incidence

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {B : BilinForm R M}
  {n : ℕ} {D : ZMod n → M}

/-- Boundary classes with the cyclic incidences away from the diagonal.
Count both incidences when there are two classes. -/
def HasCyclePairings (B : BilinForm R M) (D : ZMod n → M) : Prop :=
  ∀ i j, i ≠ j → B (D i) (D j) =
    (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0)

/-- Off the diagonal each incidence in either direction contributes one. -/
theorem hasCyclePairings_iff : B.HasCyclePairings D ↔
    ∀ i j, i ≠ j → B (D i) (D j) =
      (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0) := Iff.rfl

end Incidence

section Gram

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}
  {n : ℕ} {D : ZMod n → M}

open TauCeti Matrix

variable (h : B.HasCyclePairings D)

include h in
/-- The diagonal correction to the cyclic Laplacian is determined by the squares. -/
theorem HasCyclePairings.gram_eq_diagonal_sub :
    (Matrix.of fun i j ↦ B (D i) (D j)) =
      Matrix.diagonal (fun i ↦ B (D i) (D i) + cyclicLaplacian n R i i) -
        cyclicLaplacian n R := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  have he : i = j - 1 ↔ j = i + 1 := by rw [eq_sub_iff_add_eq, eq_comm]
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, h i j hij,
    cyclicLaplacian_apply, ite_eq_right hij, he]
  ring

variable [NeZero n]

include h in
/-- Pairing against a weighted cycle computes a row of the Gram matrix. -/
theorem HasCyclePairings.pairing_sum_smul (a : ZMod n → R) (k : ZMod n) :
    B (D k) (∑ i, a i • D i) =
      (B (D k) (D k) + cyclicLaplacian n R k k) * a k -
      (2 * a k - a (k - 1) - a (k + 1)) := by
  have hrow := congrArg (fun A : Matrix (ZMod n) (ZMod n) R ↦ (A *ᵥ a) k)
    h.gram_eq_diagonal_sub
  simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply,
    cyclicLaplacian_mulVec_apply] at hrow
  rw [← hrow]
  rw [← Fintype.linearCombination_apply, ← toMatrixAux_mulVec_apply]
  rfl

include h in
/-- The unweighted total is null exactly when the Gram matrix is the negative
cycle Laplacian, including both incidences on a digon or a singleton. -/
theorem HasCyclePairings.gram_eq_neg_cyclicLaplacian_iff :
    (Matrix.of fun i j ↦ B (D i) (D j)) = -cyclicLaplacian n R ↔
      ∀ i, B (D i) (∑ j, D j) = 0 := by
  rw [h.gram_eq_diagonal_sub, sub_eq_iff_eq_add, neg_add_cancel, Matrix.diagonal_eq_zero,
    funext_iff]
  have hrow := h.pairing_sum_smul (fun _ ↦ 1)
  simp only [one_smul, mul_one, ← one_add_one_eq_two, add_sub_cancel_right, sub_self,
    sub_zero] at hrow
  simp only [hrow, Pi.zero_apply]

variable (hd : ∀ i, B (D i) (∑ j, D j) = 0)

include h hd

private theorem HasCyclePairings.pairing_row (a : ZMod n → R) (i : ZMod n) :
    B (D i) (∑ j, a j • D j) = -((cyclicLaplacian n R *ᵥ a) i) := by
  have he : toMatrixAux D B = -cyclicLaplacian n R :=
    h.gram_eq_neg_cyclicLaplacian_iff.mpr hd
  rw [← Fintype.linearCombination_apply, ← toMatrixAux_mulVec_apply, he, neg_mulVec, Pi.neg_apply]

/-- Pairing two combinations on a null cycle gives the negative Laplacian form. -/
theorem HasCyclePairings.pairing_sum_sum (a b : ZMod n → R) :
    B (∑ i, a i • D i) (∑ j, b j • D j) = -(a ⬝ᵥ (cyclicLaplacian n R *ᵥ b)) := by
  simp only [BilinForm.sum_left, BilinForm.smul_left,
    h.pairing_row hd, mul_neg, Finset.sum_neg_distrib, dotProduct]

/-- Pairing with one component of a null cycle takes a cyclic second difference. -/
theorem HasCyclePairings.boundary_pairing (a : ZMod n → R) (i : ZMod n) :
    B (D i) (∑ j, a j • D j) = a (i + 1) - a i - (a i - a (i - 1)) := by
  rw [h.pairing_row hd, cyclicLaplacian_mulVec_apply]
  ring

/-- On a null cycle over an additively torsion-free ring, a combination
orthogonal to every component has constant coefficients. -/
theorem HasCyclePairings.coeff_eq_const_of_pairing_eq_zero [IsAddTorsionFree R]
    (a : ZMod n → R) (ha : ∀ j, B (D j) (∑ i, a i • D i) = 0) (i : ZMod n) :
    a i = a 0 := by
  let d (j : ZMod n) := a j - a (j - 1)
  have he (j : ZMod n) : d ((1 : ZMod n) +ᵥ j) = d j := by
    have hj := ha j
    rw [h.boundary_pairing hd] at hj
    simpa only [vadd_eq_add, add_comm 1 j, d, add_sub_cancel_right, sub_eq_zero] using hj
  have hc := eq_of_forall_vadd_one_eq he 0
  have hz : d 0 = 0 := by
    have hsum : ∑ j, d j = 0 := by
      simp only [d, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.subRight 1) a).symm
    simp only [hc, Finset.sum_const, Finset.card_univ, ZMod.card] at hsum
    exact eq_of_nsmul_eq_nsmul_of_addCommute (NeZero.ne n) (AddCommute.all _ _)
      (hsum.trans (nsmul_zero n).symm)
  refine eq_of_forall_vadd_one_eq (n := n) (f := a) ?_ 0 i
  intro j
  simpa only [vadd_eq_add, add_comm 1 j, d, add_sub_cancel_right, sub_eq_zero] using
    (hc (j + 1)).trans hz

end Gram

/-- For vectors with the off-diagonal pairings of a cycle, the vectors at positions
`1` through `n - 2` are linearly independent. A two-vertex cycle counts both adjacencies. -/
theorem linearIndependent_cycle_segment {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : LinearMap.BilinForm R M) {n : ℕ} (v : ZMod n → M)
    (h : B.HasCyclePairings v) :
    LinearIndependent R (fun j : Fin (n - 2) ↦ v ((j.val + 1 : ℕ) : ZMod n)) := by
  let test : M →ₗ[R] Fin (n - 2) → R := LinearMap.pi fun i ↦ B (v (i.val : ZMod n))
  let A : Matrix (Fin (n - 2)) (Fin (n - 2)) R :=
    Matrix.of fun i j ↦ test (v ((j.val + 1 : ℕ) : ZMod n)) i
  -- In the upper half of the minor, the index differences are computed before wrapping.
  have hentry (i j : Fin (n - 2)) (hij : i ≤ j) :
      A i j = if i = j then 1 else 0 := by
    have hi := i.isLt
    have hj := j.isLt
    have hle : i.val ≤ j.val := hij
    have hcast (a b : ℕ) (ha : a < n) (hb : b < n) : (a : ZMod n) = b ↔ a = b := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    have hab : (i.val : ZMod n) ≠ ((j.val + 1 : ℕ) : ZMod n) :=
      (hcast _ _ (by omega) (by omega)).not.mpr (by omega)
    have hback : (i.val : ZMod n) ≠ ((j.val + 1 : ℕ) : ZMod n) + 1 := by
      rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add]
      exact (hcast _ _ (by omega) (by omega)).not.mpr (by omega)
    have hnext : ((j.val + 1 : ℕ) : ZMod n) = (i.val : ZMod n) + 1 ↔ i = j := by
      rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, hcast _ _ (by omega) (by omega),
        Nat.add_right_cancel_iff, Fin.val_inj, eq_comm]
    simpa only [A, Matrix.of_apply, test, LinearMap.pi_apply, hnext, hback, ite_false,
      add_zero] using h _ _ hab
  have hA : A.IsLowerTriangular := fun i j hij ↦ by
    have hlt : i < j := hij
    simp only [hentry i j hlt.le, ite_eq_right hlt.ne]
  have hdet : A.det = 1 := by
    rw [A.det_of_isLowerTriangular hA]
    simp [hentry]
  exact LinearIndependent.of_comp test
    (Matrix.linearIndependent_cols_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr
      (hdet.symm ▸ isUnit_one)))

end LinearMap.BilinForm
