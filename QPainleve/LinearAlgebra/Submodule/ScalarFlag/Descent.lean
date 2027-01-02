/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
import QPainleve.RingTheory.Flat.ProjectiveDescent
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Faithfully flat detection of scalar flags

The lowering equation is tested in the module itself, including over a
nonreduced ring. Flatness of the cover suffices to compare the successive
quotients. No purity condition on the ambient inclusions is needed.
-/

public section

open scoped TensorProduct

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {Q P : Submodule R M}
    (S : Type*) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]

/-- A faithfully flat extension detects a scalar step, including the
specified constant rank of the projective quotient. -/
@[simp] theorem isScalarStep_baseChange_iff {a : R} {r : ℕ} :
    IsScalarStep (T.baseChange S) (algebraMap R S a) r (Q.baseChange S) (P.baseChange S) ↔
      IsScalarStep T a r Q P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.baseChange S (fun _ ↦
    Module.Flat.lTensor_preserves_injective_linearMap P.subtype P.subtype_injective)⟩
  have hle : Q ≤ P := baseChange_le_iff.mp h.le
  let e := baseChangeSubquotientEquivOfFlat S P Q
  have := h.finite
  have := h.projective
  have := Module.Finite.equiv e.symm
  have := Module.Projective.of_equiv e.symm
  have hr : ∀ x : PrimeSpectrum S, Module.rankAtStalk (S ⊗[R] P.Subquotient Q) x = r := by
    rw [Module.rankAtStalk_eq_of_equiv e]
    exact h.rank
  obtain ⟨hf, hp, hr⟩ := Module.finite_projective_rank_of_baseChange hr
  refine ⟨hle, hf, hp, hr, fun x hx ↦ ?_⟩
  apply (one_tmul_mem_baseChange_iff (A := S) _ _).mp
  have he := h.scalar _ ((one_tmul_mem_baseChange_iff P x).mpr hx)
  rwa [LinearMap.baseChange_tmul, algebraMap_smul, ← TensorProduct.tmul_smul,
    ← TensorProduct.tmul_sub] at he

/-- Scalar flags can be checked after any faithfully flat extension.
The two endpoints and the order on the labels are preserved. -/
@[simp] theorem isScalarFlag_baseChange_iff {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ}
    {F : Fin (n + 1) → Submodule R M} :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i)) d
      (Q.baseChange S) (P.baseChange S) (fun j ↦ (F j).baseChange S) ↔
        IsScalarFlag T c d Q P F := by
  simp only [isScalarFlag_iff_forall_step, baseChange_inj, isScalarStep_baseChange_iff]

end Submodule
