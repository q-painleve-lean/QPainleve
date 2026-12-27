/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Basic
public import QPainleve.RingTheory.LaurentSeries.Cyclic.Dual
import QPainleve.Data.ZMod.Reflection
import TauCeti.LinearAlgebra.Monomial
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Duality of local endpoint models

Reversing the residue basis changes a to -a and τ to its inverse.
The reflected Bézout pair is (ℓ, -n). To choose a new representative of
-n modulo m, the pairing includes a diagonal unit correction.
-/

public noncomputable section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries Matrix

namespace QPainleve.EndpointBlock

variable {m : ℕ} [NeZero m] {G : Type*} [Group G]

/-- Reflection of the residue basis inverts the weight when the Bézout
representative is reflected as well. -/
theorem weight_dual (τ : G) (a ℓ n : ℤ) (i : ZMod m) :
    weight τ⁻¹ (-a) ℓ (-n) (-1 - i) = (weight τ a ℓ n i)⁻¹ := by
  rw [weight_apply, weight_apply, ZMod.ediv_neg_add_val_reflect, neg_mul_neg, inv_zpow]

/-- Adjusting the representative of the dual Bézout coefficient inserts
the ratio of successive diagonal units. -/
theorem weight_dual_mul (τ : G) (a ℓ n k : ℤ) (i : ZMod m) :
    τ ^ (k * ((i + a).val : ℤ)) * weight τ a ℓ n i *
      weight τ⁻¹ (-a) (ℓ + k * a) (-n + k * m) (-1 - i) = τ ^ (k * i.val) := by
  rw [weight_apply, weight_apply, ZMod.ediv_neg_add_val_reflect, inv_zpow,
    ← zpow_add, ← zpow_sub]
  congr 1
  linear_combination k * ZMod.val_add_intCast_add_mul_ediv a i

omit [NeZero m] in
/-- All representatives of the reflected coefficient give Bézout pairs. -/
theorem dual_bezout {a ℓ n : ℤ} (h : (m : ℤ) * ℓ + a * n = 1) (k : ℤ) :
    (m : ℤ) * (ℓ + k * a) + (-a) * (-n + k * m) = 1 := by
  linear_combination h

/-- The inverse transpose of the linear factor of Frobenius in the reversed basis. -/
theorem inv_transpose_weight {R : Type*} [CommRing R] (τ : Rˣ) (a ℓ n : ℤ) :
    ((cyclicMonomialMatrix (m := m) a (weight τ a ℓ n))ᵀ)⁻¹ =
      (cyclicMonomialMatrix (-a) (weight τ⁻¹ (-a) ℓ (-n))).submatrix
        (Equiv.subLeft (-1)) (Equiv.subLeft (-1)) := by
  rw [QPainleve.LaurentSeries.inv_transpose_cyclicMonomialMatrix]
  have he : (fun i : ZMod m ↦ (weight τ a ℓ n (-1 - i))⁻¹) = weight τ⁻¹ (-a) ℓ (-n) := by
    funext i
    rw [← weight_dual, sub_sub_cancel]
  rw [he]

variable {R : Type*} [CommSemiring R] (τ : Rˣ) (k : ℤ)

/-- The perfect Laurent-linear pairing between opposite blocks. -/
def dualPairing (m : ℕ) [NeZero m] :
    (ZMod m → R⸨X⸩) ≃ₗ[R⸨X⸩] Module.Dual R⸨X⸩ (ZMod m → R⸨X⸩) :=
  (TauCeti.monomialEquiv (fun i : ZMod m ↦
    Units.map (C : R →+* R⸨X⸩).toMonoidHom (τ ^ (k * i.val)))
    (Equiv.subLeft (-1))).trans (dotProductEquiv _ _)

/-- Pair residue i with m-1-i, multiplying by the correction for k turns. -/
@[simp] theorem dualPairing_apply (x y : ZMod m → R⸨X⸩) :
    dualPairing τ k m x y =
      ∑ i, C (↑(τ ^ (k * i.val)) : R) * x i * y (-1 - i) := by
  rw [dualPairing, LinearEquiv.trans_apply]
  change _ ⬝ᵥ y = _
  rw [dotProduct]
  symm
  apply Fintype.sum_equiv (Equiv.subLeft (-1))
  intro i
  rw [TauCeti.monomialEquiv_apply, Equiv.symm_apply_apply]
  rfl

/-- Recover a dual coordinate by testing on the reflected basis vector. -/
@[simp] theorem dualPairing_symm_apply (f : Module.Dual R⸨X⸩ (ZMod m → R⸨X⸩)) (i : ZMod m) :
    (dualPairing τ k m).symm f i =
      C (↑(τ ^ (k * i.val))⁻¹ : R) * f (Pi.single (-1 - i) 1) := by
  rw [dualPairing, LinearEquiv.symm_trans_apply, TauCeti.monomialEquiv_symm_apply]
  rfl

/-- The perfect pairing is horizontal for opposite shifts, including the
diagonal correction needed to use normalized Bézout representatives. -/
@[simp↓]
theorem dualPairing_frobenius (p : Rˣ) (a ℓ n : ℤ) (x y : ZMod m → R⸨X⸩) :
    dualPairing τ k m (frobenius m p τ a ℓ n x)
      (frobenius m p τ⁻¹ (-a) (ℓ + k * a) (-n + k * m) y) =
      rescale p (dualPairing τ k m x y) := by
  rw [dualPairing_apply, dualPairing_apply, map_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight (a : ZMod m))
  intro i
  rw [Equiv.coe_addRight, show -1 - (i + a) = -1 - i + ((-a : ℤ) : ZMod m) by
    rw [Int.cast_neg, ← sub_eq_add_neg, sub_sub], frobenius_apply_add,
    frobenius_apply_add, ZMod.ediv_neg_add_val_reflect, map_mul, map_mul, rescale_C]
  rw [← weight_dual_mul τ a ℓ n k i, Units.val_mul, Units.val_mul, map_mul, map_mul]
  generalize (a + i.val) / (m : ℤ) = r
  have he (u v : R) : single r u * single (-r) v = (C u * C v : R⸨X⸩) := by
    rw [single_mul_single, add_neg_cancel, ← C_apply, map_mul]
  rw [mul_assoc (C _), ← he]
  ring

omit [NeZero m] in
/-- For a normalized original coefficient choose the standard representative
of its negative, using one turn except at zero. -/
theorem dual_bezout_normalized {a ℓ n : ℤ} (h : (m : ℤ) * ℓ + a * n = 1)
    (hn : 0 ≤ n) (hm : n < m) :
    let k : ℤ := if n = 0 then 0 else 1
    (m : ℤ) * (ℓ + k * a) + (-a) * (-n + k * m) = 1 ∧
      0 ≤ -n + k * m ∧ -n + k * m < m := by
  refine ⟨dual_bezout h _, ?_⟩
  split <;> simp only [zero_mul, one_mul] <;> omega

/-- The dual of a lattice with independent coordinate bounds is obtained
by subtracting each bound from the target order and reflecting the index. -/
theorem dualPairing_mem_lattice_iff (y : ZMod m → R⸨X⸩) (s : ℤ) (e : ZMod m → ℤ) :
    (∀ x : ZMod m → R⸨X⸩, (∀ i, x i ∈ lattice R R (e i)) →
      dualPairing τ k m x y ∈ lattice R R s) ↔
      ∀ i, y (-1 - i) ∈ lattice R R (s - e i) := by
  constructor
  · intro h i
    let u := τ ^ (k * (i.val : ℤ))
    have hx : (Pi.single i (single (e i) (↑u⁻¹ : R)) : ZMod m → R⸨X⸩) ∈
        Submodule.pi Set.univ (fun l ↦ lattice R R (e l)) :=
      Submodule.le_comap_single_pi _ (single_mem_lattice le_rfl _)
    have ht := h _ fun l ↦ hx l trivial
    simp only [dualPairing_apply, Pi.single_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ht
    rw [C_apply, single_mul_single, zero_add, show (↑(τ ^ (k * i.val)) : R) * ↑u⁻¹ = 1 from
      Units.mul_inv u, mem_lattice_iff] at ht
    rw [mem_lattice_iff]
    intro n hn
    simpa only [coeff_single_mul, add_sub_cancel_right, one_mul] using
      ht (n + e i) (lt_sub_iff_add_lt.mp hn)
  · intro h x hx
    rw [dualPairing_apply]
    apply Submodule.sum_mem
    intro i _
    have hu : C (↑(τ ^ (k * i.val)) : R) ∈ lattice R R 0 := single_mem_lattice le_rfl _
    simpa only [zero_add, add_sub_cancel] using mul_mem_lattice (mul_mem_lattice hu (hx i)) (h i)

/-- For arbitrary weights, the dual bound reflects the indices and
subtracts the integral coordinate cutoff from the target order. -/
theorem dualPairing_weightedLattice_iff {Γ : Type*} [Ring Γ] [LinearOrder Γ]
    [FloorRing Γ] (w : ZMod m → Γ) (c : Γ)
    (y : ZMod m → R⸨X⸩) (s : ℤ) :
    (∀ x ∈ weightedLattice R R w c, dualPairing τ k m x y ∈ lattice R R s) ↔
      ∀ i, y (-1 - i) ∈ lattice R R (s - ⌈c - w i⌉) := by
  simp only [mem_weightedLattice_iff_forall_mem_lattice, dualPairing_mem_lattice_iff]

private theorem reflected_cutoff (i : ZMod m) (c : ℚ) (s : ℤ) :
    s - ⌈c - (i.val : ℚ) / m⌉ =
      ⌈(s : ℚ) - (⌈(m : ℚ) * c⌉ : ℚ) / m - ((-1 - i).val : ℚ) / m⌉ := by
  have hm : 0 < (m : ℚ) := by exact_mod_cast NeZero.pos m
  have hi : ((-1 - i).val : ℚ) = m - 1 - i.val := by exact_mod_cast ZMod.val_neg_one_sub i
  apply eq_of_forall_lt_iff
  intro l
  rw [lt_sub_comm, ← Int.le_sub_one_iff, Int.ceil_le, Int.lt_ceil, hi]
  have h := Int.ceil_le (z := (m : ℤ) * (s - l - 1) + i.val) (a := (m : ℚ) * c)
  push_cast at h ⊢
  refine Iff.trans ?_ (Iff.trans h.symm ?_)
  · field_simp
    constructor <;> intro <;> linarith
  · rw [← Int.lt_add_one_iff]
    rw [← Int.cast_lt (R := ℚ)]
    push_cast
    field_simp
    constructor <;> intro <;> linarith

/-- For the residue weights, duality preserves the filtration and reflects
its level after rounding up to the nearest multiple of 1/m. -/
theorem dualPairing_residueLattice_iff (y : ZMod m → R⸨X⸩) (s : ℤ) (c : ℚ) :
    (∀ x ∈ weightedLattice R R (fun i : ZMod m ↦ (i.val : ℚ) / m) c,
      dualPairing τ k m x y ∈ lattice R R s) ↔
      y ∈ weightedLattice R R (fun i : ZMod m ↦ (i.val : ℚ) / m)
        (s - (⌈(m : ℚ) * c⌉ : ℚ) / m) := by
  rw [dualPairing_weightedLattice_iff, mem_weightedLattice_iff_forall_mem_lattice]
  conv_rhs => rw [(Equiv.subLeft (-1 : ZMod m)).surjective.forall]
  simp only [Equiv.subLeft_apply, reflected_cutoff]

/-- At integral ramified levels no rounding is needed. -/
theorem dualPairing_residueLattice_div_iff (y : ZMod m → R⸨X⸩) (s h : ℤ) :
    (∀ x ∈ weightedLattice R R (fun i : ZMod m ↦ (i.val : ℚ) / m) (h / (m : ℚ)),
      dualPairing τ k m x y ∈ lattice R R s) ↔
      y ∈ weightedLattice R R (fun i : ZMod m ↦ (i.val : ℚ) / m) (s - h / (m : ℚ)) := by
  rw [dualPairing_residueLattice_iff, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne m),
    Int.ceil_intCast]

end QPainleve.EndpointBlock
