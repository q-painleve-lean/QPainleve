/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.JetRecovery
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-! # Recovering the extended steps from the original jets -/

public section

open Polynomial Module
open scoped TensorProduct

namespace Submodule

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

/-- Even for a nonflat extension the image of the original restricted step
determines the extended step. The polynomial witness can be taken over the
original ring, and the intersection need not be recomputed after extension. -/
theorem HasPolynomialDenominators.mem_baseChange_iff_exists_aeval_mem
    {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    {H : Submodule R M} {T : End R M} {F : ℤ → Submodule R M}
    (h : H.HasPolynomialDenominators T) (hh : H ≤ H.comap T)
    (ha : Antitone F) (hex : ⨆ j, F j = ⊤) (ht : ∀ j, (F j).map T ≤ F (j + 1))
    (x : A ⊗[R] M) (n : ℤ) :
    x ∈ (F n).baseChange A ↔ ∃ p : R[X], IsUnit (p.eval 0) ∧
      (aeval T p).baseChange A x ∈ (F n ⊓ H).baseChange A := by
  constructor
  · have hs : F n ⊓ H ≤ (F n ⊓ H).comap T :=
      fun _ hy ↦ ⟨ha (by omega : n ≤ n + 1) (ht n (mem_map_of_mem hy.1)), hh hy.2⟩
    exact fun hx ↦ exists_aeval_mem_baseChange hs
      (fun y ↦ (h.mem_iff_exists_aeval_mem_inf ha hex ht y n).mp) hx
  · rintro ⟨p, hp, hm⟩
    let G (j : ℤ) := ((F j).baseChange A).restrictScalars R
    let φ : End A (A ⊗[R] M) →ₐ[R] End R (A ⊗[R] M) :=
      Algebra.lsmul R R _
    have hg : Antitone G := fun _ _ hij ↦ restrictScalars_mono R (baseChange_mono A (ha hij))
    have he : ⨆ j, G j = ⊤ := by
      rw [← restrictScalars_iSup, ← baseChange_iSup, hex, baseChange_top, restrictScalars_top]
    have hu (j : ℤ) : (G j).map (φ (T.baseChange A)) ≤ G (j + 1) := by
      have hφ (D) : φ D = D.restrictScalars R := LinearMap.ext fun _ ↦ rfl
      rw [hφ]
      simpa only [baseChange_map, restrictScalars_map] using
        restrictScalars_mono R (baseChange_mono A (ht j))
    apply (Module.End.aeval_mem_iff_of_isUnit_eval_zero hg he hu hp x n).mp
    rw [aeval_algHom_apply, ← Module.End.baseChange_aeval]
    exact baseChange_mono A inf_le_left hm

end Submodule
