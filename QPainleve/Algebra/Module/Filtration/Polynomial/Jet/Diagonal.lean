/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Jet.Basic
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Simultaneous.Translate
import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed.Basic

/-! # Weighted jets from a surjective diagonal on positive rows -/

public section

open scoped Pointwise
open Polynomial Module

open Submodule

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    {e : {i // 0 < b i} → ℤ}
    (hpos : Function.Surjective (filtrationDiagonal (fun i : {i // 0 < b i} ↦ F i) e))

include hz hpos

/-- A surjective diagonal on the positive rows gives simultaneous first jets
at every positive cut. -/
theorem surjective_restriction_positiveStep_of_diagonal [Finite Pos] (a : Pos → ℤ) :
    Function.Surjective (Subquotient.restriction (fun i ↦ positiveStep ha hs i (a i))
      (fun i ↦ z • positiveStep ha hs i (a i))) := by
  obtain ⟨c, n, -, hd, -, hl, hk⟩ :=
    exists_surjective_simultaneous_of_filtrationDiagonal (b := fun i : Pos ↦ b i)
      (fun i _ ↦ ha i i.prop) hpos (fun i ↦ a i.val)
  have h := surjective_simultaneous_add_zsmul
    (map_lsmul_X_eq_add (fun i : Pos ↦ hs i i.prop) hz) hl n
  have ea : a = c + (n : ℤ) • (fun i : Pos ↦ b i) :=
    funext fun i ↦ (hk ⟨i, i.prop⟩).symm
  subst a
  refine surjective_restriction_positiveStep_of_positive ha hs ?_ h hz.2
  intro i
  rw [Pi.add_apply, Pi.add_apply, add_right_comm]
  exact add_le_add_left (hd ⟨i, i.prop⟩) _

/-- For any positive bounds the quotient by `X ^ k` is determined by the
weighted jets, with the representative in each row given by restriction.
One surjective diagonal at an unrelated cut suffices. -/
theorem existsUnique_positiveStepJetEquiv_of_diagonal [Finite Pos] (a : Pos → ℤ) (k : ℕ) :
    ∃! e : QuotSMulTop (z ^ k) ↥(⨅ i : Pos, positiveStep ha hs i (a i)) ≃ₗ[R]
        ∀ i : Pos, (F i (a i)).Subquotient (F i (a i + k • b i)),
      ∀ x : ↥(⨅ i : Pos, positiveStep ha hs i (a i)), ∀ i : Pos,
        e (Submodule.Quotient.mk x) i =
          Submodule.Quotient.mk (⟨x.val, (mem_positiveStep ha hs).mp ((mem_iInf _).mp x.prop i)⟩ :
            F i (a i)) :=
  existsUnique_positiveStepJetEquiv ha hs hz
    (surjective_restriction_positiveStep_of_diagonal hz ha hs hpos a) k

end QPainleve
