/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import TauCeti.Data.ZMod.IntCast
public import QPainleve.LinearAlgebra.Basis.CoefficientFlag

/-!
# Constant frames for iterates of a cyclic block

The coefficient vector in degree `s` is read from degree `s / m` in row `s % m`.
A Frobenius step moves it to degree `s + a` and multiplies it by a scalar.
Thus the same adapted basis controls the row orders of all the iterates, even
for negative slope and positive characteristic.
-/

public section

open scoped LaurentSeries
open HahnSeries TauCeti.LaurentSeries Module

namespace QPainleve.ToricQConnection

variable {K : Type*} [Field K] {m : ℕ} [NeZero m] {ι : Type*}

private def rowCoeff (Y : Matrix (ZMod m) ι K⸨X⸩) (s : ℤ) : ι → K :=
  fun j ↦ (Y s j).coeff (s / m)

private theorem rowCoeff_step (a : ℤ) (u : ZMod m → Kˣ) (q : Kˣ)
    (Y : Matrix (ZMod m) ι K⸨X⸩) (s : ℤ) :
    rowCoeff (cyclicMonomialMatrix a u * Y.map (rescale q)) (s + a) =
      (↑(u s * q ^ (s / m : ℤ)) : K) • rowCoeff Y s := by
  funext j
  have he : (s + a) / (m : ℤ) - (a + (s : ZMod m).val) / (m : ℤ) =
      s / (m : ℤ) := by
    have hh := Int.emod_add_mul_ediv s (m : ℤ)
    rw [ZMod.val_intCast, sub_eq_iff_eq_add', ← Int.add_mul_ediv_left _ _
      (Int.natCast_ne_zero.mpr (NeZero.ne m)), add_assoc, hh, add_comm]
  simp only [rowCoeff, Matrix.mul_apply, cyclicMonomialMatrix_apply, Int.cast_add,
    add_left_inj, ite_mul, zero_mul, Fintype.sum_ite_eq, Matrix.map_apply,
    coeff_single_mul, he, coeff_rescale, Units.val_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem rowCoeff_iterate (a : ℤ) (u : ZMod m → Kˣ) (q : Kˣ)
    (Y : Matrix (ZMod m) ι K⸨X⸩) (s : ℤ) (i : ℕ) :
    ∃ c : Kˣ,
      rowCoeff ((fun X ↦ cyclicMonomialMatrix a u * X.map (rescale q))^[i] Y)
        (s + i * a) = (c : K) • rowCoeff Y s := by
  induction i with
  | zero => exact ⟨1, by simp⟩
  | succ i ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← add_assoc,
      rowCoeff_step, hc, smul_smul]
    exact ⟨_ * c, rfl⟩


/-- Suppose a vector of split block coefficients vanishes below order `H`.
One constant basis of its multiplicity space puts every column `F^i X`
in the row filtration with lower bound `H + (j + i*a - k) / m`, where
`k` is the ramified residue and `j` is the copy number. The twists at
zero and infinity correspond respectively to `H = 0` and `H = 1`. -/
theorem exists_basis_cyclicRow_bound {w : ℕ} (a : ℤ)
    (u : ZMod m → Kˣ) (q : Kˣ) (X : Matrix (ZMod m) (Fin w) K⸨X⸩) (H : ℤ)
    (hx : ∀ k j, X k j ∈ lattice K K H) :
    ∃ B : Basis (Fin w) K (Fin w → K),
      ∀ (i : ℕ) (k : ZMod m) (j : Fin w) (t : ℤ),
      (t : ℚ) < H + (j.val + i * (a : ℚ) - k.val) / m →
      B.repr (fun l ↦
        (((fun Y ↦ cyclicMonomialMatrix a u * Y.map (rescale q))^[i] X) k l).coeff t) j = 0 := by
  let f (n : ℕ) := rowCoeff X (m * H + n)
  obtain ⟨b, hb⟩ := Basis.exists_repr_eq_zero_of_lt K f
  let e : Fin (finrank K (Fin w → K)) ≃ Fin w := finCongr (by simp)
  refine ⟨b.reindex e, ?_⟩
  intro i k j t ht
  let s : ℤ := m * t + k.val - i * a
  have hs : s < m * H + j.val := by
    have hm : 0 < (m : ℚ) := by exact_mod_cast NeZero.pos m
    field_simp at ht
    unfold s
    exact_mod_cast (show (m : ℚ) * t + k.val - i * (a : ℚ) < m * H + j.val by linarith)
  have he : rowCoeff
      ((fun Y ↦ cyclicMonomialMatrix a u * Y.map (rescale q))^[i] X) (s + i * a) =
      fun l ↦ (((fun Y ↦ cyclicMonomialMatrix a u * Y.map (rescale q))^[i] X) k l).coeff t := by
    have hk : (k.val : ℤ) / (m : ℤ) = 0 := by
      rw [← Int.natCast_ediv, Nat.div_eq_of_lt k.val_lt, Nat.cast_zero]
    funext l
    simp only [rowCoeff, s, sub_add_cancel, add_comm ((m : ℤ) * t),
      Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m)), hk, zero_add]
    simp
  obtain ⟨z, hz⟩ := rowCoeff_iterate a u q X s i
  rw [← he, hz, map_smul, smul_apply, smul_eq_mul]
  apply mul_eq_zero_of_right
  rcases lt_or_ge s (m * H) with hs' | hs'
  · have hx' : rowCoeff X s = 0 := by
      funext l
      exact (mem_lattice_iff ..).mp (hx _ l) _ <|
        (Int.ediv_lt_iff_lt_mul (by exact_mod_cast NeZero.pos m)).mpr (by rwa [mul_comm H])
    rw [hx', map_zero]
    rfl
  · have hn : (s - m * H).toNat < (e.symm j).val := by
      rw [show (e.symm j).val = j.val by simp [e]]
      omega
    rw [Basis.repr_reindex_apply]
    have h := hb _ _ hn
    simp only [f, Int.toNat_of_nonneg (sub_nonneg.mpr hs'), add_sub_cancel] at h
    exact h

end QPainleve.ToricQConnection
