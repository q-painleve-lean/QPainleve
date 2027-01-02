/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Surjective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-! # Clearing denominators by polynomials invertible at zero -/

public section

open Polynomial Module
open scoped TensorProduct

namespace Submodule

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Every element can be moved into `H` by a polynomial in `T` with unit
constant term. The polynomial may depend on the element. -/
def HasPolynomialDenominators (H : Submodule R M) (T : End R M) : Prop :=
  ∀ x : M, ∃ p : R[X], IsUnit (p.eval 0) ∧ aeval T p x ∈ H

variable {P Q : Submodule R M} {T : End R M}

/-- Elementwise criterion for polynomial denominators. -/
theorem hasPolynomialDenominators_iff {H : Submodule R M} : H.HasPolynomialDenominators T ↔
    ∀ x : M, ∃ p : R[X], IsUnit (p.eval 0) ∧ aeval T p x ∈ H := Iff.rfl

/-- The constant polynomial one clears denominators for the full module. -/
@[simp] theorem hasPolynomialDenominators_top (T : End R M) :
    (⊤ : Submodule R M).HasPolynomialDenominators T :=
  fun _ ↦ ⟨1, by simp, mem_top⟩

/-- A denominator for a submodule also clears denominators for any larger submodule. -/
theorem HasPolynomialDenominators.mono (h : P.HasPolynomialDenominators T) (hle : P ≤ Q) :
    Q.HasPolynomialDenominators T := by
  intro x
  obtain ⟨p, hp, hx⟩ := h x
  exact ⟨p, hp, hle hx⟩

/-- Polynomial denominators pull back along an intertwining linear map. -/
theorem HasPolynomialDenominators.comap {N : Type*} [AddCommMonoid N] [Module R N]
    (hp : P.HasPolynomialDenominators T) {g : N →ₗ[R] M} {D : End R N}
    (h : T ∘ₗ g = g ∘ₗ D) : (P.comap g).HasPolynomialDenominators D := by
  intro z
  obtain ⟨p, hu, hz⟩ := hp (g z)
  refine ⟨p, hu, ?_⟩
  rw [mem_comap, ← LinearMap.comp_apply, ← End.aeval_comp_of_comp_eq h]
  exact hz

/-- Two denominators can be multiplied to clear an intersection.
Only the first submodule needs to be invariant. -/
theorem HasPolynomialDenominators.inf (hp : P.HasPolynomialDenominators T)
    (hq : Q.HasPolynomialDenominators T) (ht : P ≤ P.comap T) :
    (P ⊓ Q).HasPolynomialDenominators T := by
  intro x
  obtain ⟨p, hp₀, hx⟩ := hp x
  obtain ⟨q, hq₀, hy⟩ := hq (aeval T p x)
  refine ⟨q * p, by rw [eval_mul]; exact hq₀.mul hp₀, ?_⟩
  rw [map_mul, mul_apply_eq_comp]
  exact ⟨aeval_apply_smul_mem_of_le_comap hx q T ht, hy⟩

/-- A finite family of invariant submodules admitting polynomial
denominators admits simultaneous denominators. -/
theorem HasPolynomialDenominators.iInf {ι : Type*} [Finite ι] {F : ι → Submodule R M}
    (h : ∀ i, (F i).HasPolynomialDenominators T) (ht : ∀ i, F i ≤ (F i).comap T) :
    (⨅ i, F i).HasPolynomialDenominators T := by
  classical
  have aux (s : Finset ι) : (⨅ i ∈ s, F i).HasPolynomialDenominators T := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      rw [Finset.iInf_insert]
      exact (h i).inf ih (ht i)
  let := Fintype.ofFinite ι
  simpa using aux Finset.univ

end

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q : Submodule R M} {T : End R M}

/-- It suffices to cover the module by invariant submodules whose
quotients modulo `Q` are finite and carry a surjective action.
No global finite generation is needed. -/
theorem hasPolynomialDenominators_of_finite_subquotient (hq : Q ≤ Q.comap T)
    (h : ∀ x : M, ∃ P : Submodule R M, x ∈ P ∧ P ≤ P.comap T ∧
      P ≤ P.map T ⊔ Q ∧ Module.Finite R (P.Subquotient Q)) :
    Q.HasPolynomialDenominators T := by
  intro x
  obtain ⟨P, hx, hp, hs, hf⟩ := h x
  obtain ⟨p, hp₀, he⟩ := exists_eval_zero_eq_one_le_comap_aeval hp hq hs
  exact ⟨p, hp₀.symm ▸ isUnit_one, he hx⟩

/-- After arbitrary scalar extension each element still admits a denominator
over the original ring. Invariance of the target allows denominators for
summands to be multiplied. -/
theorem exists_aeval_mem_baseChange
    {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {P Q : Submodule R M} {T : End R M} (ht : Q ≤ Q.comap T)
    (h : ∀ x ∈ P, ∃ p : R[X], IsUnit (p.eval 0) ∧ aeval T p x ∈ Q)
    {A : Type*} [Semiring A] [Algebra R A] {x : A ⊗[R] M} (hx : x ∈ P.baseChange A) :
    ∃ p : R[X], IsUnit (p.eval 0) ∧ (aeval T p).baseChange A x ∈ Q.baseChange A := by
  have hm (p : R[X]) {y : A ⊗[R] M} (hy : y ∈ Q.baseChange A) :
      (aeval T p).baseChange A y ∈ Q.baseChange A :=
    baseChange_apply_mem_baseChange (f := aeval T p)
      (fun _ hz ↦ aeval_apply_smul_mem_of_le_comap hz p T ht) hy
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | tmul a m =>
    obtain ⟨p, hp, he⟩ := h _ m.property
    refine ⟨p, hp, ?_⟩
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact tmul_mem_baseChange_of_mem a he
  | add y z hy hz =>
    obtain ⟨p, hp, hy⟩ := hy
    obtain ⟨q, hq, hz⟩ := hz
    refine ⟨q * p, by rw [eval_mul]; exact hq.mul hp, ?_⟩
    rw [map_add, map_add]
    apply add_mem
    · rw [map_mul, LinearMap.baseChange_mul, mul_apply_eq_comp]
      exact hm q hy
    · rw [mul_comm q, map_mul, LinearMap.baseChange_mul, mul_apply_eq_comp]
      exact hm p hz

/-- Polynomial denominators for an invariant submodule persist under commutative
scalar extension. -/
theorem HasPolynomialDenominators.baseChange
    {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {H : Submodule R M} {T : End R M} (h : H.HasPolynomialDenominators T)
    (ht : H ≤ H.comap T) (A : Type*) [CommSemiring A] [Algebra R A] :
    (H.baseChange A).HasPolynomialDenominators (T.baseChange A) := by
  intro x
  obtain ⟨p, hp, hx⟩ := exists_aeval_mem_baseChange (P := ⊤) ht (fun y _ ↦ h y)
    (show x ∈ (⊤ : Submodule R M).baseChange A by rw [baseChange_top]; exact mem_top)
  refine ⟨p.map (algebraMap R A), ?_, ?_⟩
  · rw [eval_zero_map]
    exact hp.map (algebraMap R A)
  · rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq R A _).symm,
      ← Module.End.baseChange_aeval]
    exact hx

end Submodule
