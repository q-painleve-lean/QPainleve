/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Cyclic.Determinant
public import QPainleve.RingTheory.LaurentSeries.Multiplicity
import all TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import all TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.Algebra.Group.Action.CyclicShift
import Mathlib.Data.ZMod.Units
import TauCeti.Data.ZMod.Basic
import QPainleve.Data.ZMod.IntCast
import TauCeti.RingTheory.HahnSeries.Addition

/-!
# Local endpoint blocks of toric q-connections

Use the residue basis of the punctured lattice with relation `u^m = τ^n z`. The
matrix below is the linear factor of Frobenius, i.e. the **inverse** connection
matrix. A shear of the second coordinate multiplies Frobenius by a power of z.
All coefficients are taken over an arbitrary commutative ring.
-/

public noncomputable section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.EndpointBlock

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]

/-- The arrow out of residue `i` carries a constant from `τ^ℓ` and from each wrap
around the relation `u^m = τ^n z`. -/
def weight {G : Type*} [Group G] (τ : G) (a ℓ n : ℤ) (i : ZMod m) : G :=
  τ ^ (ℓ + n * ((a + i.val) / m))

/-- The coordinates of `u^s` in the residue basis, for any signed exponent. -/
def monomial {A : Type*} [Monoid A] [Zero A] (m : ℕ) (τ : Aˣ) (n s : ℤ) : ZMod m → A⸨X⸩ :=
  Pi.single (s : ZMod m) (single (s / m) (↑(τ ^ (n * (s / m))) : A))

/-- The endpoint Frobenius, viewed as an automorphism over the constant ring. -/
def frobenius (m : ℕ) (p τ : Rˣ) (a ℓ n : ℤ) :
    (ZMod m → R⸨X⸩) ≃ₗ[R] (ZMod m → R⸨X⸩) :=
  (Equiv.addRight (a : ZMod m)).monomialRescaleEquiv
    (fun i ↦ (a + i.val) / m) (weight τ a ℓ n) (fun _ ↦ p)

variable (p τ : Rˣ) (a ℓ n : ℤ)

omit [NeZero m] in
/-- The constant multiplier on the arrow out of residue `i`. -/
@[simp] theorem weight_apply {G : Type*} [Group G] (τ : G) (a ℓ n : ℤ) (i : ZMod m) :
    weight τ a ℓ n i = τ ^ (ℓ + n * ((a + i.val) / m)) := by rfl

/-- In residue coordinates only the class of `s` carries a nonzero candidate. -/
theorem monomial_def {A : Type*} [Monoid A] [Zero A] (τ : Aˣ) (n : ℤ) (m : ℕ) (s : ℤ) :
    monomial m τ n s =
      Pi.single (s : ZMod m) (single (s / m) (↑(τ ^ (n * (s / m))) : A)) := by rfl

omit [NeZero m] in
/-- The output at the translated residue comes from rescaling the input at `i`. -/
@[simp] theorem frobenius_apply_add (x : ZMod m → R⸨X⸩) (i : ZMod m) :
    frobenius m p τ a ℓ n x (i + a) =
      single ((a + i.val) / m) (↑(weight τ a ℓ n i) : R) * rescale p (x i) :=
  Equiv.monomialRescaleEquiv_apply_apply _ _ _ _ _ i
omit [NeZero m] in
/-- Read an arbitrary output at the residue obtained by reversing the translation. -/
theorem frobenius_apply (x : ZMod m → R⸨X⸩) (j : ZMod m) :
    frobenius m p τ a ℓ n x j =
      single ((a + (j - (a : ZMod m)).val) / m) (↑(weight τ a ℓ n (j - (a : ZMod m))) : R) *
        rescale p (x (j - a)) := by
  simpa only [sub_add_cancel] using frobenius_apply_add p τ a ℓ n x (j - a)


omit [NeZero m] in
/-- Reverse the arrow multiplier before undoing the dilation. -/
@[simp] theorem frobenius_symm_apply (y : ZMod m → R⸨X⸩) (i : ZMod m) :
    (frobenius m p τ a ℓ n).symm y i =
      rescale p⁻¹ (single (-((a + i.val) / m)) (↑(weight τ a ℓ n i)⁻¹ : R) * y (i + a)) :=
  Equiv.monomialRescaleEquiv_symm_apply _ _ _ _ _ i

/-- Each residue vector generates the cyclic block under forward shifts and
Laurent scalar multiplication, even over a ring with zero divisors. -/
theorem eq_top_of_single_mem_of_stable (h : (m : ℤ) * ℓ + a * n = 1)
    {W : Submodule R⸨X⸩ (ZMod m → R⸨X⸩)}
    (hw : Set.MapsTo (frobenius m p τ a ℓ n) W W)
    {i : ZMod m} (hi : Pi.single i (1 : R⸨X⸩) ∈ W) : W = ⊤ := by
  have hall (r : ℕ) : Pi.single (i + (r : ZMod m) * a) (1 : R⸨X⸩) ∈ W := by
    induction r with
    | zero => simpa using hi
    | succ r ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      let j := i + (r : ZMod m) * a
      let F := frobenius m p τ a ℓ n
      let y : ZMod m → R⸨X⸩ := Pi.single (j + a) 1
      have hy : F.symm y = F.symm y j • Pi.single j (1 : R⸨X⸩) := by
        funext k
        by_cases e : k = j
        · subst k
          simp
        · simp [F, frobenius_symm_apply, y, e]
      have hmem : F.symm y ∈ W := hy.symm ▸ W.smul_mem (F.symm y j) ih
      change y ∈ W
      rw [← F.apply_symm_apply y]
      exact hw hmem
  have ha := (ZMod.isUnit_intCast_iff_isCoprime a m).mpr ⟨ℓ, n, by linear_combination h⟩
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun R⸨X⸩ (ZMod m))).mpr fun j ↦ ?_
  obtain ⟨r, hr⟩ := (IsUnit.isUnit_iff_mulRight_bijective.mp ha).surjective (j - i)
  simpa [Pi.basisFun_apply, hr] using hall r.val

/-- The linear factor after rescaling is the cyclic monomial matrix. -/
theorem frobenius_eq_mulVec (x : ZMod m → R⸨X⸩) :
    frobenius m p τ a ℓ n x =
      (cyclicMonomialMatrix a (weight τ a ℓ n)).mulVec (rescale p ∘ x) := by
  rw [cyclicMonomialMatrix, LinearMap.toMatrix'_mulVec]
  rfl

omit [NeZero m] in
/-- Semilinearity over the punctured disc. -/
@[simp] theorem frobenius_smul (t : R⸨X⸩) (x : ZMod m → R⸨X⸩) :
    frobenius m p τ a ℓ n (t • x) = rescale p t • frobenius m p τ a ℓ n x := by
  ext i : 1
  simp [frobenius, Equiv.monomialRescaleEquiv_apply, mul_left_comm]

/-- At the residue representatives the monomials are exactly the standard basis vectors. -/
theorem monomial_val {A : Type*} [Monoid A] [Zero A] (τ : Aˣ) (n : ℤ) (i : ZMod m) :
    monomial m τ n i.val = Pi.single i 1 := by
  have hi : (i.val : ℤ) / m = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.val_lt)
  rw [monomial, hi, mul_zero, zpow_zero, Units.val_one, single_zero_one,
    Int.cast_natCast, ZMod.natCast_zmod_val]

/-- One step on all powers of `u`, including negative powers. -/
@[simp] theorem frobenius_monomial (m : ℕ) [NeZero m] (s : ℤ) :
    frobenius m p τ a ℓ n (monomial m τ n s) =
      (↑(p ^ (s / m)) * (↑(τ ^ ℓ) : R)) • monomial m τ n (s + a) := by
  have hd : (s + a) / (m : ℤ) = s / m + (a + (s : ZMod m).val) / m := by
    rw [ZMod.val_intCast, add_comm (s / _),
      ← Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m))]
    congr 1
    linear_combination -(Int.emod_add_mul_ediv s (m : ℤ))
  funext j
  obtain ⟨i, rfl⟩ := (Equiv.addRight (a : ZMod m)).surjective j
  rw [Equiv.coe_addRight, frobenius_apply_add]
  by_cases hi : i = (s : ZMod m)
  · subst i
    simp only [monomial, Pi.single_eq_same, rescale_single, single_mul_single, Pi.smul_apply,
      Int.cast_add, hd, weight, ← TauCeti.hahnSeries_single_smul,
      smul_eq_mul, mul_add, zpow_add, Units.val_mul]
    rw [add_comm ((a + _) / _)]
    congr 1
    simp only [mul_assoc, mul_comm, mul_left_comm]
  · simp [monomial, hi]

/-- Multiplication by a whole number of turns in the ramified parameter. -/
theorem monomial_add_mul (m : ℕ) [NeZero m] (s k : ℤ) :
    monomial m τ n (s + m * k) =
      (↑(τ ^ (n * k)) : R) • (unitX ^ k : R⸨X⸩ˣ) • monomial m τ n s := by
  simp only [monomial, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m)),
    Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
    ← Pi.single_smul']
  apply congrArg (Pi.single (s : ZMod m))
  rw [Units.smul_def, val_unitX_zpow, smul_eq_mul, single_mul_single, one_mul,
    ← TauCeti.hahnSeries_single_smul, smul_eq_mul, mul_add, zpow_add, Units.val_mul,
    add_comm k, mul_comm]

omit [NeZero m] in
/-- Shearing y by z^k adjusts the Bézout coefficient of m and fixes n. -/
theorem shear_bezout {a ℓ n : ℤ} (h : (m : ℤ) * ℓ + a * n = 1) (k : ℤ) :
    (m : ℤ) * (ℓ - k * n) + (a + k * m) * n = 1 := by
  linear_combination h

/-- The ramified parameter is unchanged by a shear. The extra turns are
exactly multiplication by z^k, including negative k. -/
theorem shear_frobenius (p τ : Rˣ) (a ℓ n k : ℤ) (x : ZMod m → R⸨X⸩) :
    frobenius m p τ (a + k * m) (ℓ - k * n) n x =
      (unitX ^ k : R⸨X⸩ˣ) • frobenius m p τ a ℓ n x := by
  have he : ((a + k * m : ℤ) : ZMod m) = (a : ZMod m) := by simp
  funext j
  obtain ⟨i, rfl⟩ := (Equiv.addRight (a : ZMod m)).surjective j
  rw [Equiv.coe_addRight, Pi.smul_apply, frobenius_apply_add]
  conv_lhs => rw [← he, frobenius_apply_add]
  have hd : (a + k * m + i.val) / (m : ℤ) = (a + i.val) / m + k := by
    rw [add_right_comm, Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne m)]
  rw [weight_apply, weight_apply, hd, show ℓ - k * n + n * ((a + i.val) / (m : ℤ) + k) =
    ℓ + n * ((a + i.val) / (m : ℤ)) by ring, Units.smul_def, val_unitX_zpow,
    smul_eq_mul, ← mul_assoc, single_mul_single, one_mul, add_comm k]

/-- After removing `z^a`, the full turn has eigenvalue `τ p^(s+(a−1)(m−1)/2)` on `u^s`. -/
theorem iterate_frobenius_monomial (h : (m : ℤ) * ℓ + a * n = 1) (s : ℤ) :
    (unitX ^ (-a) : R⸨X⸩ˣ) • (frobenius m p τ a ℓ n)^[m] (monomial m τ n s) =
      (↑(p ^ (s + (a - 1) * (m - 1 : ℤ) / 2)) * (τ : R)) • monomial m τ n s := by
  have ha := (ZMod.isUnit_intCast_iff_isCoprime a m).mpr ⟨ℓ, n, by linear_combination h⟩
  rw [ha.iterate_eq_of_shift_ediv p (fun _ ↦ (↑(τ ^ ℓ) : R))
    (frobenius m p τ a ℓ n) (monomial m τ n) (frobenius_monomial p τ a ℓ n m) s,
    monomial_add_mul, Finset.prod_const, Finset.card_univ, ZMod.card, smul_comm,
    smul_comm (unitX ^ (-a) : R⸨X⸩ˣ), ← mul_smul, zpow_neg, inv_smul_smul,
    mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_mul, ← zpow_add, mul_comm ℓ, mul_comm n a, h, zpow_one]

omit [NeZero m] in
/-- Each iteration dilates the scalar by another factor of `p`. -/
@[simp] theorem iterate_frobenius_smul (k : ℕ) (t : R⸨X⸩) (x : ZMod m → R⸨X⸩) :
    (frobenius m p τ a ℓ n)^[k] (t • x) =
      rescale (p ^ k) t • (frobenius m p τ a ℓ n)^[k] x := by
  rw [TauCeti.iterate_smul_of_equivariant (frobenius_smul p τ a ℓ n) t x k,
    ← AlgEquiv.coe_pow, ← map_pow]

/-- Coordinate formula for the normalized full turn, on arbitrary Laurent series. -/
@[simp↓] theorem iterate_frobenius_apply (h : (m : ℤ) * ℓ + a * n = 1)
    (x : ZMod m → R⸨X⸩) (i : ZMod m) :
    ((unitX ^ (-a) : R⸨X⸩ˣ) • (frobenius m p τ a ℓ n)^[m] x) i =
      (↑(p ^ ((i.val : ℤ) + (a - 1) * (m - 1 : ℤ) / 2)) * (τ : R)) •
        rescale (p ^ m) (x i) := by
  have hx : x = ∑ j : ZMod m, x j • monomial m τ n j.val := by
    simp only [monomial_val, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [hx, ← pow_apply_eq_iterate, map_sum, Finset.smul_sum]
  simp_rw [pow_apply_eq_iterate, iterate_frobenius_smul, smul_comm (unitX ^ (-a) : R⸨X⸩ˣ),
    iterate_frobenius_monomial p τ a ℓ n h, monomial_val, ← Pi.single_smul, smul_eq_mul]
  simp

/-- The product of arrow constants recovers the endpoint label by Bézout. -/
theorem prod_weight {G : Type*} [CommGroup G] (τ : G) (a ℓ n : ℤ)
    (h : (m : ℤ) * ℓ + a * n = 1) :
    ∏ i : ZMod m, weight τ a ℓ n i = τ := by
  simp only [weight, Finset.prod_zpow_eq_zpow_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum]
  rw [ZMod.sum_add_val_ediv, mul_comm n a, h, zpow_one]

/-- The determinant of the inverse connection matrix, with the cyclic sign retained
in all characteristics. -/
theorem det_cyclicMonomialMatrix_weight {S : Type*} [CommRing S] (t : Sˣ)
    (h : (m : ℤ) * ℓ + a * n = 1) :
    (cyclicMonomialMatrix a (weight t a ℓ n : ZMod m → Sˣ)).det =
      (-1) ^ (m - 1) * single a (t : S) := by
  have ha := (ZMod.isUnit_intCast_iff_isCoprime a m).mpr ⟨ℓ, n, by linear_combination h⟩
  rw [det_cyclicMonomialMatrix, ZMod.sign_addRight_of_isUnit ha, prod_weight t a ℓ n h]
  simp

section Multiplicity

variable {K α : Type*} [CommSemiring K] {ι : α → Type*}
    {m : α → ℕ} {W : Submodule K⸨X⸩ (∀ t, ι t → ZMod (m t) → K⸨X⸩)}
    {V : ∀ t, Submodule K (ι t → K)}

/-- The Frobenius of a family of endpoint blocks preserves each multiplicity
constraint. Within one label the arrow multiplier is independent of the copy,
even when the ranks and primitive pairs vary across labels. -/
theorem stable_of_multiplicity (p : Kˣ) (v : α → Kˣ) (a ℓ n : α → ℤ)
    (h : HasMultiplicity W V) :
    Set.MapsTo (AddMonoidHom.piMap fun t ↦ AddMonoidHom.piMap fun _ : ι t ↦
      (frobenius (m t) p (v t) (a t) (ℓ t) (n t)).toLinearMap.toAddMonoidHom) W W := by
  intro x hx
  apply (h.mem_iff _).mpr
  intro t j k
  change (fun i ↦ (frobenius (m t) p (v t) (a t) (ℓ t) (n t) (x t i) j).coeff k) ∈ V t
  simp only [frobenius_apply, coeff_single_mul, coeff_rescale, ← mul_assoc]
  exact (V t).smul_mem _ ((h.mem_iff x).mp hx t (j - a t)
    (k - ((a t + (j - (a t : ZMod (m t))).val) / m t)))

end Multiplicity

end QPainleve.EndpointBlock
