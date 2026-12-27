/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.FieldTheory.FunctionField.Divisor
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import QPainleve.GroupTheory.GroupAction.CyclicOrbit

/-!
# Degree bounds on multiplicative orbits of the rational line

Distinct orbits stay disjoint, and the shift has infinite order, so no place
is counted twice. The bounds at zero and infinity are counted separately.
-/

public section

open scoped RatFunc
open Polynomial Finset

namespace TauCeti.Divisor

variable {K ι : Type*} [Field K]

local notation "Pt" => Place K (RatFunc K)
local notation "at₀" => Place.adicOfIrreducible (irreducible_X_sub_C (0 : K))
local notation "at∞" => Place.infty K

/-- Sum the orders at zero, infinity, and finitely many translates in
pairwise disjoint orbits. Nonnegative coefficients elsewhere contribute
with their full residue degrees to the degree bound. -/
theorem sum_two_ends_orbits_le_degree [Fintype ι]
    (D : Divisor K (RatFunc K)) (q : Kˣ) (hq : ¬ IsOfFinOrder q)
    (t : ι → Kˣ) (ht : ∀ i j, i ≠ j → t i / t j ∉ Subgroup.zpowers q)
    (I : ι → Finset ℤ)
    (hout : ∀ P : Pt, P ≠ at₀ → P ≠ at∞ →
      (∀ i, ∀ k ∈ I i, P ≠ Place.adicOfIrreducible (irreducible_X_sub_C
        ((t i * q ^ k : Kˣ) : K))) → 0 ≤ D.coeff P) :
    D.coeff at₀ + D.coeff at∞ + ∑ i, ∑ k ∈ I i, D.coeff
      (Place.adicOfIrreducible (irreducible_X_sub_C ((t i * q ^ k : Kˣ) : K))) ≤
      Divisor.degree D := by
  classical
  let C (x : Σ _ : ι, ℤ) : Pt :=
    Place.adicOfIrreducible (irreducible_X_sub_C ((t x.1 * q ^ x.2 : Kˣ) : K))
  have hi : Function.Injective C := by
    have hu := (MulAction.injective_zpow_smul_iff_pairwise t hq).mpr fun i j hij ↦
      (MulAction.disjoint_orbit_subgroup_iff _).mpr (ht i j hij)
    rintro ⟨i, k⟩ ⟨j, l⟩ he
    have heq : t i * q ^ k = t j * q ^ l :=
      Units.val_injective (Place.adicOfIrreducible_X_sub_C_injective he)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (a₁ := (i, k)) (a₂ := (j, l))
      (by simpa only [smul_eq_mul, mul_comm] using heq))
    rfl
  let J := (univ.sigma I).image C
  have hn : at∞ ∉ J := by
    intro he
    obtain ⟨x, _, he⟩ := mem_image.mp he
    exact Place.adicOfIrreducible_ne_infty _ he
  have hz : at₀ ∉ J := by
    intro he
    obtain ⟨x, _, he⟩ := mem_image.mp he
    exact (t x.1 * q ^ x.2).ne_zero (Place.adicOfIrreducible_X_sub_C_injective he)
  have he := sum_coeff_le_degree D (insert at₀ (insert at∞ J)) (by
    intro P hP
    simp only [mem_insert] at hP
    rcases hP with rfl | rfl | hP
    · exact Place.degree_adicOfIrreducible_X_sub_C _
    · exact Place.degree_infty K
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hP
      exact Place.degree_adicOfIrreducible_X_sub_C _) (by
    intro P hP
    simp only [mem_insert, not_or] at hP
    refine hout P hP.1 hP.2.1 fun i k hk he ↦ hP.2.2 ?_
    exact mem_image.mpr ⟨⟨i, k⟩, mem_sigma.mpr ⟨mem_univ _, hk⟩, he.symm⟩)
  have h₀ : at₀ ∉ insert at∞ J :=
    fun hx ↦ (mem_insert.mp hx).elim (Place.adicOfIrreducible_ne_infty _) hz
  rw [sum_insert h₀, sum_insert hn, ← add_assoc] at he
  unfold J at he
  rw [sum_image hi.injOn, sum_sigma] at he
  exact he

end TauCeti.Divisor
