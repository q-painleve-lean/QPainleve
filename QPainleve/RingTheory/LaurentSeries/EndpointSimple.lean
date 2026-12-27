/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock
import TauCeti.GroupTheory.GroupAction.Hom
import QPainleve.LinearAlgebra.Submodule.DiagonalInvariant
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.StdBasis

/-!
# Simplicity of a cyclic endpoint block

After a full turn the normalized action is diagonal and semilinear.
Its coordinate multipliers belong to distinct dilation orbits. Support
reduction thus extracts a coordinate vector from any nonzero stable subspace.
The single-step action visits all other residues.
-/

public section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.EndpointBlock

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
  (p τ : Rˣ) (a ℓ n : ℤ)

omit [NeZero m] in
/-- Each iteration dilates the scalar by another factor of `p`. -/
theorem iterate_frobenius_smul (k : ℕ) (t : R⸨X⸩) (x : ZMod m → R⸨X⸩) :
    (frobenius m p τ a ℓ n)^[k] (t • x) =
      rescale (p ^ k) t • (frobenius m p τ a ℓ n)^[k] x := by
  rw [TauCeti.iterate_smul_of_equivariant (frobenius_smul p τ a ℓ n) t x k,
    ← AlgEquiv.coe_pow, ← map_pow]

/-- Coordinate formula for the normalized full turn, on arbitrary Laurent series. -/
theorem iterate_frobenius_apply (h : (m : ℤ) * ℓ + a * n = 1)
    (x : ZMod m → R⸨X⸩) (i : ZMod m) :
    ((unitX ^ (-a) : R⸨X⸩ˣ) • (frobenius m p τ a ℓ n)^[m] x) i =
      (↑(p ^ ((i.val : ℤ) + (a - 1) * (m - 1 : ℤ) / 2)) * (τ : R)) •
        rescale (p ^ m) (x i) := by
  have hx : x = ∑ j : ZMod m, x j • monomial m τ n j.val := by
    simp only [monomial_val, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [hx, ← pow_apply_eq_iterate, map_sum, Finset.smul_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [pow_apply_eq_iterate, iterate_frobenius_smul, smul_comm,
      iterate_frobenius_monomial p τ a ℓ n h, monomial_val]
    simp
  · intro j _ hj
    rw [pow_apply_eq_iterate, iterate_frobenius_smul, smul_comm,
      iterate_frobenius_monomial p τ a ℓ n h, monomial_val]
    simp [Ne.symm hj]
  · simp

/-- Two distinct residues give distinct dilation orbits. This uses only
multiplicative cancellation and infinite order of the dilation. -/
theorem eq_zero_of_rescale_residue [IsCancelMulZero R]
    (hp : Function.Injective fun k : ℤ ↦ p ^ k) {i j : ZMod m}
    (hij : i ≠ j) (x : R⸨X⸩)
    (hx : rescale (p ^ m) x = (↑(p ^ ((j.val : ℤ) - i.val)) : R) • x) : x = 0 := by
  ext k
  apply coeff_eq_zero_of_rescale_eq_smul hx
  intro he
  have he' := Units.ext he
  rw [← zpow_natCast, ← zpow_mul] at he'
  have hz : (m : ℤ) * k = (j.val : ℤ) - i.val := hp he'
  have := congrArg (fun t : ℤ ↦ (t : ZMod m)) hz
  simp at this
  exact hij (sub_eq_zero.mp this.symm).symm

/-- Remove the common scalar and power of the uniformizer from the full turn. -/
theorem mem_rescale_of_stable (h : (m : ℤ) * ℓ + a * n = 1)
    {W : Submodule R⸨X⸩ (ZMod m → R⸨X⸩)}
    (hw : Set.MapsTo (frobenius m p τ a ℓ n) W W) (x : ZMod m → R⸨X⸩) (hx : x ∈ W) :
    (fun i : ZMod m ↦ (↑(p ^ i.val) : R) • rescale (p ^ m) (x i)) ∈ W := by
  let c := p ^ ((a - 1) * (m - 1 : ℤ) / 2) * τ
  have he : (unitX ^ (-a) : R⸨X⸩ˣ) • (frobenius m p τ a ℓ n)^[m] x =
      (c : R) • (fun i : ZMod m ↦ (↑(p ^ i.val) : R) • rescale (p ^ m) (x i)) := by
    funext i
    rw [iterate_frobenius_apply p τ a ℓ n h, zpow_add, zpow_natCast,
      Units.val_mul, mul_assoc, Pi.smul_apply, smul_comm, mul_smul]
    rfl
  have hm := W.smul_mem (↑(unitX ^ (-a) : R⸨X⸩ˣ) : R⸨X⸩) (hw.iterate m hx)
  rw [← Units.smul_def, he] at hm
  simpa only [← mul_smul, Units.inv_mul, one_smul] using W.smul_of_tower_mem (↑c⁻¹ : R) hm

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
  rw [eq_top_iff, ← (Pi.basisFun R⸨X⸩ (ZMod m)).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨u, hu⟩ := ha
  have hb : ((j - i) * (↑u⁻¹ : ZMod m)) * a = j - i := by
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  simpa [Pi.basisFun_apply, hb] using hall ((j - i) * (↑u⁻¹ : ZMod m)).val

variable {K : Type*} [Field K] {p τ : Kˣ} {a ℓ n : ℤ}
  {W : Submodule K⸨X⸩ (ZMod m → K⸨X⸩)}

/-- In a stable subspace, a nonzero entry forces the corresponding coordinate
line to lie in the subspace. -/
theorem single_mem_of_stable (hp : Function.Injective fun k : ℤ ↦ p ^ k)
    (h : (m : ℤ) * ℓ + a * n = 1) (hw : Set.MapsTo (frobenius m p τ a ℓ n) W W)
    {x : ZMod m → K⸨X⸩} (hx : x ∈ W) {i : ZMod m} (hi : x i ≠ 0) :
    Pi.single i (1 : K⸨X⸩) ∈ W := by
  let T (j : ZMod m) (t : K⸨X⸩) := (↑(p ^ j.val) : K) • rescale (p ^ m) t
  refine Submodule.single_mem_of_separated_action (T := T)
    (mem_rescale_of_stable p τ a ℓ n h hw) (by simp [T]) ?_ hx (Set.toFinite _) hi
  intro j k hjk t ht
  apply eq_zero_of_rescale_residue p hp hjk t
  simp only [T, map_one, smul_mul_assoc, one_mul] at ht
  rw [zpow_sub, zpow_natCast, zpow_natCast, mul_comm (p ^ k.val), Units.val_mul, mul_smul,
    ← ht, ← mul_smul, Units.inv_mul, one_smul]

/-- For infinite-order dilation a primitive cyclic block has no proper
nonzero invariant subspace over the Laurent field. Only forward stability
is needed. No algebraic closure assumption is required. -/
theorem eq_bot_or_eq_top_of_stable (hp : Function.Injective fun k : ℤ ↦ p ^ k)
    (h : (m : ℤ) * ℓ + a * n = 1) (hw : Set.MapsTo (frobenius m p τ a ℓ n) W W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact Or.inr (eq_top_of_single_mem_of_stable p τ a ℓ n h hw
    (single_mem_of_stable hp h hw hx hi))

end QPainleve.EndpointBlock
