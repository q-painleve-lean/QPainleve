/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Adjacent
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Splitting

/-! # The diagonal condition across adjacent flags -/

public section

open Module

namespace Submodule

open Subquotient

variable {ι R W : Type*} [Finite ι] [CommRing R] [AddCommGroup W] [Module R W]
    {r : ι → ℕ} {P : ι → ℤ → Submodule R W} {A : ι → ℤ → Module.End R W}
    {t : ∀ i, ℤ → Fin (r i) → R} {d : ∀ i, ℤ → Fin (r i) → ℕ}
    {C : ∀ i, ℤ → Fin (r i + 1) → Submodule R W}

local notation "row(" j ")" => fun i n ↦ C i n (j i)

/-- A surjective diagonal with finite projective kernel at one set of
flag positions gives the same properties at any positions one degree
lower. Only the two adjacent flags are needed. Their quotient ranks
and operators may vary with the degree. -/
theorem surjective_finite_projective_filtrationDiagonal_sub_one_of_scalarFlag
    {c : ι → ℤ} {s : ∀ i, Fin (r i + 1)}
    (H : ∀ i n, c i - 1 ≤ n → n ≤ c i →
      IsScalarFlag (A i n) (t i n) (d i n) (P i (n + 1)) (P i n) (C i n))
    (hs : Function.Surjective (filtrationDiagonal row(s) c))
    (hfin : Module.Finite R (intersectionStep row(s) c))
    (hp : Module.Projective R (intersectionStep row(s) c))
    (j : ∀ i, Fin (r i + 1)) :
    Function.Surjective (filtrationDiagonal row(j) (c - 1)) ∧
      Module.Finite R (intersectionStep row(j) (c - 1)) ∧
      Projective R (intersectionStep row(j) (c - 1)) := by
  let U := fun i ↦ C i (c i - 1) (j i)
  let V := fun i ↦ C i (c i) (s i)
  have he (i : ι) := H i (c i - 1) le_rfl (by omega)
  have hk (i : ι) := H i (c i) (by omega) le_rfl
  simp only [sub_add_cancel] at he
  have h : V ≤ U := fun i ↦ ((hk i).mem_Icc (s i)).2.trans ((he i).mem_Icc (j i)).1
  have hu (i : ι) := (he i).finite_projective_rankAtStalk_subquotient_of_adjacent
    (hk i) (j i) (s i)
  have hf' (i : ι) := (hu i).1
  have hp' (i : ι) := (hu i).2.1
  rw [filtrationDiagonal_def] at hs ⊢
  rw [intersectionStep_def] at hfin hp ⊢
  have hr := surjective_restriction_of_surjective_pi_mkQ U V h hs
  exact ⟨surjective_pi_mkQ_of_le U V h hs, finite_iInf_of_surjective_restriction U V h hr,
    projective_iInf_of_surjective_restriction U V h hr⟩

end Submodule
