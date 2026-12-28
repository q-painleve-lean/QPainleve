/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.FaithfullyFlat.Noncommutative
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
public import Mathlib.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Descent along pure ring maps

Purity of a linear map can be tested after extension along a pure ring map.
For submodules the test uses the inclusion of the extended submodule.
-/

public section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable {S : Type*} [CommRing S] [Algebra R S]

open TensorProduct

/-- A pure structure map induces a pure inclusion into the extended module. -/
theorem LinearMap.IsPure.mk_one {S : Type*} [Ring S] [Algebra R S]
    (hs : (Algebra.linearMap R S).IsPure) :
    (TensorProduct.mk R S M 1).IsPure := by
  rw [TensorProduct.mk_one_eq_rTensor_comp_lid_symm]
  exact (hs.rTensor M).comp (TensorProduct.lid R M).symm.isPure

/-- Extension along a pure ring map detects purity of arbitrary linear maps. -/
theorem LinearMap.isPure_baseChange_iff_of_isPure (hs : (Algebra.linearMap R S).IsPure)
    {N : Type*} [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} :
    (f.baseChange S).IsPure ↔ f.IsPure := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.baseChange S⟩
  have he : TensorProduct.mk R S N 1 ∘ₗ f =
      (f.baseChange S).restrictScalars R ∘ₗ TensorProduct.mk R S M 1 := by
    ext
    simp
  apply IsPure.of_comp (g := TensorProduct.mk R S N 1)
  rw [he]
  exact (h.restrictScalars (R := R)).comp hs.mk_one

/-- A pure extension detects membership by tensoring a vector with one. -/
theorem Submodule.one_tmul_mem_baseChange_iff_of_isPure {A : Type*} [Ring A] [Algebra R A]
    (hp : (Algebra.linearMap R A).IsPure) (U : Submodule R M) (x : M) :
    (1 : A) ⊗ₜ[R] x ∈ U.baseChange A ↔ x ∈ U := by
  have he := LinearMap.ker_baseChange_of_surjective A _ U.mkQ_surjective
  rw [ker_mkQ] at he
  rw [← he, LinearMap.mem_ker, LinearMap.baseChange_tmul]
  refine ⟨fun h ↦ (Quotient.mk_eq_zero U).mp ?_, fun h ↦ ?_⟩
  · exact (injective_iff_map_eq_zero _).mp (hp.mk_one (M := M ⧸ U)).injective _ h
  · rw [mkQ_apply, (Quotient.mk_eq_zero U).mpr h, tmul_zero]

/-- Extension along a pure ring map reflects containment of submodules. -/
theorem Submodule.baseChange_le_iff_of_isPure {A : Type*} [Ring A] [Algebra R A]
    (hp : (Algebra.linearMap R A).IsPure) {P Q : Submodule R M} :
    P.baseChange A ≤ Q.baseChange A ↔ P ≤ Q :=
  ⟨fun h x hx ↦ (one_tmul_mem_baseChange_iff_of_isPure hp Q x).mp
    (h (tmul_mem_baseChange_of_mem 1 hx)), baseChange_mono A⟩

variable [Module.FaithfullyFlat R S]

/-- A linear map is pure if and only if its faithfully flat base change is pure. -/
@[simp] theorem LinearMap.isPure_baseChange_iff {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} : (f.baseChange S).IsPure ↔ f.IsPure :=
  isPure_baseChange_iff_of_isPure (Module.FaithfullyFlat.isPure_linearMap R S)

/-- Purity of an inclusion can be checked on the extended submodule. -/
@[simp] theorem Submodule.isPure_subtype_baseChange_iff {U : Submodule R M} :
    (U.baseChange S).subtype.IsPure (M := ↥(U.baseChange S)) ↔ U.subtype.IsPure :=
  ⟨fun h ↦ (LinearMap.isPure_baseChange_iff (S := S)).mp
    (h.comp (Submodule.toBaseChange.toLinearEquiv S U).isPure), isPure_subtype_baseChange S⟩

namespace Submodule

section Scalar

variable {A : Type*} [CommSemiring A] (B : Type*) [CommRing B] [Algebra A B]
    {U V : Type*} [AddCommMonoid U] [Module A U] [AddCommGroup V] [Module A V]

/-- Difference between the action of a section and its evaluated scalar action. -/
private noncomputable def scalarDefect (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A) :
    U →ₗ[A] Module.End A V :=
  a - p.smulRight (c • LinearMap.id)

private theorem scalarDefect_apply (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A)
    (u : U) (v : V) :
    scalarDefect a p c u v = a u v - (p u * c) • v := by
  simp [scalarDefect, mul_smul]

/-- The bilinear difference with the scalar action commutes with extension of scalars. -/
private theorem scalarDefect_baseChange (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A) :
    (scalarDefect a p c).baseChange₂ B =
      scalarDefect (a.baseChange₂ B) (Module.Dual.baseChange B p) (algebraMap A B c) := by
  unfold scalarDefect
  rw [LinearMap.baseChange₂_sub]
  congr 1
  ext u v
  simp [Module.Dual.baseChange_apply_tmul, algebraMap_smul]

/-- Express a scalar condition as containment of the image of a bilinear map. -/
private theorem scalarDefect_le_iff (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A)
    (P Q : Submodule A V) :
    map₂ (scalarDefect a p c) ⊤ P ≤ Q ↔
      ∀ x ∈ P, ∀ b : U, a b x - (p b * c) • x ∈ Q := by
  rw [map₂_le]
  simp only [mem_top, forall_true_left, scalarDefect_apply]
  exact ⟨fun h x hx b ↦ h b x hx, fun h b x hx ↦ h x hx b⟩

/-- The scalar condition on all sections persists after arbitrary extension. -/
theorem scalarDefect_le_baseChange
    (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A) (P Q : Submodule A V)
    (h : ∀ x ∈ P, ∀ b : U, a b x - (p b * c) • x ∈ Q) :
    ∀ x ∈ P.baseChange B, ∀ b : B ⊗[A] U,
      a.baseChange₂ B b x - (Module.Dual.baseChange B p b * algebraMap A B c) • x ∈
        Q.baseChange B := by
  rw [← scalarDefect_le_iff, ← scalarDefect_baseChange,
    ← baseChange_top (A := B) (R := A) (M := U), ← baseChange_map₂]
  exact baseChange_mono B ((scalarDefect_le_iff _ _ _ _ _).mpr h)

end Scalar

variable {A : Type*} [CommRing A] (B : Type*) [CommRing B] [Algebra A B]
    {U V : Type*} [AddCommMonoid U] [Module A U] [AddCommGroup V] [Module A V]

/-- A pure extension detects the scalar condition on all sections. -/
theorem scalarDefect_le_baseChange_iff (hp : (Algebra.linearMap A B).IsPure)
    (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A) (P Q : Submodule A V) :
    (∀ x ∈ P.baseChange B, ∀ b : B ⊗[A] U,
      a.baseChange₂ B b x - (Module.Dual.baseChange B p b * algebraMap A B c) • x ∈
        Q.baseChange B) ↔
    ∀ x ∈ P, ∀ b : U, a b x - (p b * c) • x ∈ Q := by
  rw [← scalarDefect_le_iff, ← scalarDefect_le_iff, ← scalarDefect_baseChange,
    ← baseChange_top (A := B) (R := A) (M := U), ← baseChange_map₂]
  exact baseChange_le_iff_of_isPure hp

end Submodule
