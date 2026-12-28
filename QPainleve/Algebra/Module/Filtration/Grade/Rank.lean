/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Grade.Interval
public import QPainleve.LinearAlgebra.Exact.Rank
public import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Int

/-! # Stalk ranks of finite filtration intervals -/

public section

namespace Submodule

open Module

variable {R A M : Type*} [CommRing R] [Ring A] [SMul R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M]
    {F : ℤ → Submodule A M} {l r : ℤ}
    (ha : ∀ i, l ≤ i → i < r → F (i + 1) ≤ F i)
    (hf : ∀ i ∈ Set.Ico l r, Module.Finite R ((F i).Subquotient (F (i + 1))))
    (hp : ∀ i ∈ Set.Ico l r, Module.Flat R ((F i).Subquotient (F (i + 1))))

include ha hf hp

/-- Each grade contributes its own rank at the chosen prime. -/
theorem rankAtStalk_filtrationInterval_eq_sum (h : l ≤ r) (p : PrimeSpectrum R) :
    rankAtStalk ((F l).Subquotient (F r)) p =
      ∑ i : Set.Ico l r, rankAtStalk ((F i).Subquotient (F (i + 1))) p := by
  rw [Finset.sum_set_coe (f := fun i ↦
    rankAtStalk ((F i).Subquotient (F (i + 1))) p) (Set.Ico l r), Set.toFinset_Ico]
  induction r using Int.inductionOn' (b := l) with
  | pred r hr => omega
  | zero =>
    have : Subsingleton ((F l).Subquotient (F l)) :=
      Subquotient.subsingleton_iff.mpr le_rfl
    simp
  | succ r hr ih =>
    have ha' (i) (hi : l ≤ i) (hi' : i < r) := ha i hi (by omega)
    have hf' (i) (hi : l ≤ i) (hi' : i < r) := hf i ⟨hi, by omega⟩
    have hp' (i) (hi : l ≤ i) (hi' : i < r) := hp i ⟨hi, by omega⟩
    have hfPrefix := finite_filtrationInterval_of_steps (R := R) ha' hr hf'
    have htPrefix := flat_filtrationInterval (R := R) ha' hr hp'
    have hfGrade := hf r ⟨hr, by omega⟩
    have htGrade := hp r ⟨hr, by omega⟩
    obtain ⟨he, hi, hs⟩ := Subquotient.shortExact_restrictScalars R
      (filtrationInterval_le_of_steps ha' hr) (ha r hr (by omega))
    have hfTotal := Module.Finite.of_exact he hs
    have htTotal := he.flat_of_injective_of_surjective hi hs
    rw [he.rankAtStalk_eq_add_of_flat hi hs p, add_comm,
      ih ha' (fun i hi ↦ hf' i hi.1 hi.2) (fun i hi ↦ hp' i hi.1 hi.2) hr,
      ← Finset.insert_Ico_right_eq_Ico_add_one hr, Finset.sum_insert (by simp), add_comm]

end Submodule
