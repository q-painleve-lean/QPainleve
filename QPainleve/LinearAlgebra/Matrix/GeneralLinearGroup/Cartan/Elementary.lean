/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import QPainleve.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Cokernel
public import QPainleve.LinearAlgebra.Matrix.Cokernel.Length
import QPainleve.Algebra.BigOperators.Fin
import TauCeti.Data.Fintype.Fin

/-!
# Smith exponents of an elementary modification

For a map between standard lattices, a cokernel of length `w` supported
scheme-theoretically on the closed point gives exactly `w` ones at the end
of the ordered tuple. Reversing the map puts `w` negative ones at the start.
Both descriptions are characterizations, including the existence of the
integral representative on the appropriate side.
-/

public section

open Finset IsLocalRing

namespace Matrix.GeneralLinearGroup

variable {n w : ℕ}

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (g : GL (Fin n) K)

/-- For an integral representative, having cokernel killed by the
maximal ideal is equivalent to having no exponent above one. -/
theorem maximalIdeal_le_annihilator_cokernel_mulVecLin_iff
    {A : Matrix (Fin n) (Fin n) R} (hA : A.map (algebraMap R K) = g.val) :
    maximalIdeal R ≤ Module.annihilator R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) ↔
      ∀ i, g.cartanExponents R i ≤ 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
  simpa using g.pow_mem_annihilator_cokernel_mulVecLin_iff hA hϖ 1

/-- Elementary modifications of length `w` with integral matrix `A` have
ordered Smith exponents ending with `w` ones, and conversely. -/
theorem maximalIdeal_le_annihilator_and_length_cokernel_mulVecLin_eq_iff
    {A : Matrix (Fin n) (Fin n) R} (hA : A.map (algebraMap R K) = g.val) :
    (maximalIdeal R ≤ Module.annihilator R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) ∧
      Module.length R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) = ↑w) ↔
      w ≤ n ∧ g.cartanExponents R = fun i ↦ if n ≤ i.val + w then 1 else 0 := by
  rw [g.maximalIdeal_le_annihilator_cokernel_mulVecLin_iff hA,
    g.length_cokernel_mulVecLin_eq_sum_cartanExponents hA, ENat.natCast_inj]
  constructor
  · exact fun ⟨h, hw⟩ ↦ g.monotone_cartanExponents.le_and_eq_ite_of_sum_toNat_eq
      (g.cartanExponents_nonneg_of_map_eq hA) h hw
  · rintro ⟨hw, he⟩
    rw [he]
    refine ⟨fun i ↦ by dsimp only; split <;> simp, ?_⟩
    dsimp only
    rw [sum_boole, Int.toNat_natCast, Fin.card_filter_le_val_add, min_eq_right hw]

/-- The order of the determinant agrees with the corank of the reduction
precisely for elementary modifications. In that case the reduction rank
is the exact cut between the zero and unit exponents. -/
theorem addVal_det_eq_sub_rank_iff_cartanExponents_eq_ite
    {A : Matrix (Fin n) (Fin n) R} (hA : A.map (algebraMap R K) = g.val) :
    IsDiscreteValuationRing.addVal R A.det = ↑(n - (A.map (residue R)).rank) ↔
      g.cartanExponents R = fun i ↦ if (A.map (residue R)).rank ≤ i.val then 1 else 0 := by
  let r := (A.map (residue R)).rank
  have hr : r ≤ n := by simpa [r] using (A.map (residue R)).rank_le_card_height
  have h := g.maximalIdeal_le_annihilator_and_length_cokernel_mulVecLin_eq_iff (w := n - r) hA
  have he (i : Fin n) : n ≤ i.val + (n - r) ↔ r ≤ i.val := by omega
  have hc := A.length_cokernel_mulVecLin_eq_card_sub_rank_iff (maximalIdeal R)
  rw [Fintype.card_fin] at hc
  change Module.length R _ = ↑(n - r) ↔ _ at hc
  simp_rw [← hc, and_self, he, and_iff_right (Nat.sub_le n r)] at h
  rw [g.addVal_det_eq_sum_cartanExponents hA,
    ← g.length_cokernel_mulVecLin_eq_sum_cartanExponents hA]
  exact h

/-- An elementary integral representative exists exactly for the specified
Smith tuple. No choice of a matrix over the valuation ring is required. -/
theorem exists_map_eq_and_maximalIdeal_le_annihilator_and_length_cokernel_mulVecLin_eq_iff :
    (∃ A : Matrix (Fin n) (Fin n) R, A.map (algebraMap R K) = g.val ∧
      maximalIdeal R ≤ Module.annihilator R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) ∧
      Module.length R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) = ↑w) ↔
      w ≤ n ∧ g.cartanExponents R = fun i ↦ if n ≤ i.val + w then 1 else 0 := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact (g.maximalIdeal_le_annihilator_and_length_cokernel_mulVecLin_eq_iff hA).mp h
  · intro h
    have h₀ : ∀ i, 0 ≤ g.cartanExponents R i := by
      rw [h.2]
      intro i
      dsimp only
      split <;> simp
    choose b hb using (g.cartanExponents_nonneg_iff).mp h₀
    have hA : (Matrix.of b).map (algebraMap R K) = g.val := Matrix.ext hb
    exact ⟨_, hA, (g.maximalIdeal_le_annihilator_and_length_cokernel_mulVecLin_eq_iff hA).mpr h⟩

/-- For the reverse modification the integral representative belongs to
the inverse, and the `w` nonzero exponents come first with sign `-1`. -/
theorem exists_map_eq_inv_and_maximalIdeal_le_annihilator_and_length_cokernel_mulVecLin_eq_iff :
    (∃ A : Matrix (Fin n) (Fin n) R, A.map (algebraMap R K) = (g⁻¹).val ∧
      maximalIdeal R ≤ Module.annihilator R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) ∧
      Module.length R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) = ↑w) ↔
      w ≤ n ∧ g.cartanExponents R = fun i ↦ if i.val < w then -1 else 0 := by
  rw [g⁻¹.exists_map_eq_and_maximalIdeal_le_annihilator_and_length_cokernel_mulVecLin_eq_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · funext i
    have hi := congrFun h i.rev
    rw [cartanExponents_inv, Fin.rev_rev, Fin.val_rev] at hi
    split_ifs at hi ⊢ <;> omega
  · funext i
    simp only [cartanExponents_inv, h, Fin.val_rev]
    split_ifs <;> omega

end Matrix.GeneralLinearGroup
