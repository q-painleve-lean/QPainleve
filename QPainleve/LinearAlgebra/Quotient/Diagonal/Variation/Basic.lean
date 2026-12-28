/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Defects
public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import Mathlib.Algebra.Module.LinearMap.Index
import QPainleve.LinearAlgebra.Quotient.Subquotient.Index
import TauCeti.RingTheory.Length.Free

/-! # Relative dimensions and the variation of the diagonal index -/

public section

open LinearMap Module

namespace Submodule

variable {ι K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    {P Q : ι → Submodule K M} (h : ∀ i, (P i).Commensurable (Q i))

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "E" => (LinearMap.pi fun i ↦ mkQ (Q i))

include h

/-- Two pointwise commensurable finite families give diagonals with
simultaneously finite kernels. -/
theorem finite_ker_pi_mkQ_iff_of_commensurable [Finite ι] :
    Module.Finite K (ker D) ↔ Module.Finite K (ker E) := by
  have : ∀ i, Module.Finite K ((P i).Subquotient (Q i)) :=
    fun i ↦ (commensurable_iff_finite.mp (h i)).1
  have : ∀ i, Module.Finite K ((Q i).Subquotient (P i)) :=
    fun i ↦ (commensurable_iff_finite.mp (h i)).2
  exact ⟨fun _ ↦ Subquotient.finite_ker_pi_mkQ_of_subquotient P Q inferInstance,
    fun _ ↦ Subquotient.finite_ker_pi_mkQ_of_subquotient Q P inferInstance⟩

/-- Two pointwise commensurable finite families give diagonals with
simultaneously finite cokernels. -/
theorem finite_cokernel_pi_mkQ_iff_of_commensurable [Finite ι] :
    Module.Finite K ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) ↔
      Module.Finite K ((∀ i, M ⧸ Q i) ⧸ LinearMap.range E) := by
  have : ∀ i, Module.Finite K ((P i).Subquotient (Q i)) :=
    fun i ↦ (commensurable_iff_finite.mp (h i)).1
  have : ∀ i, Module.Finite K ((Q i).Subquotient (P i)) :=
    fun i ↦ (commensurable_iff_finite.mp (h i)).2
  exact ⟨Subquotient.finite_cokernel_pi_mkQ_of_subquotient P Q,
    Subquotient.finite_cokernel_pi_mkQ_of_subquotient Q P⟩

/-- Relative dimensions measure the change in index, including for
incomparable steps. Only the original diagonal needs finite defects. -/
theorem index_pi_mkQ_eq_add_sum_lengthIndex [Fintype ι]
    [Module.Finite K (ker D)] [Module.Finite K ((∀ i, M ⧸ P i) ⧸ LinearMap.range D)] :
    (E).index = (D).index + ∑ i, lengthIndex (Q i) (P i) := by
  let L := P ⊓ Q
  have hP (i) : (L i).Commensurable (P i) := (Commensurable.refl _).inf_left (h i).symm
  have hQ (i) : (L i).Commensurable (Q i) := (h i).inf_left (.refl _)
  have := (finite_cokernel_pi_mkQ_iff_of_commensurable hP).mpr inferInstance
  have := (finite_ker_pi_mkQ_iff_of_commensurable h).mp inferInstance
  have hp := Subquotient.index_pi_mkQ_eq_add_finrank (show L ≤ P from inf_le_left)
  have hq := Subquotient.index_pi_mkQ_eq_add_finrank (show L ≤ Q from inf_le_right)
  have : ∀ i, Module.Finite K ((P i).Subquotient (L i)) :=
    fun i ↦ (commensurable_iff_finite.mp (hP i)).2
  have : ∀ i, Module.Finite K ((Q i).Subquotient (L i)) :=
    fun i ↦ (commensurable_iff_finite.mp (hQ i)).2
  have hj (i) : lengthIndex (Q i) (P i) = (finrank K ((Q i).Subquotient (L i)) : ℤ) -
      finrank K ((P i).Subquotient (L i)) := by
    rw [Commensurable.lengthIndex_eq_sub (hQ i) (hP i) inf_le_right inf_le_left,
      toNat_length_eq_finrank, toNat_length_eq_finrank]
  simp only [hp, hq, hj, finrank_pi_fintype, Nat.cast_sum, Finset.sum_sub_distrib]
  abel

end Submodule
