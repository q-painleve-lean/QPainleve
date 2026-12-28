/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-! # Testing scalar actions on a generating section -/

public section

variable {A : Type*} [CommSemiring A] {U V : Type*} [AddCommMonoid U] [Module A U]
    [AddCommGroup V] [Module A V]

/-- A generator over a chart suffices for the scalar test. Even a general
linear evaluation is allowed in this version. -/
theorem Submodule.scalar_iff_generator
    (a : U →ₗ[A] Module.End A V) (p : U →ₗ[A] A)
    {z : U} (hz : span A {z} = ⊤) (u : A) (x : V) (Q : Submodule A V) :
    (∀ b, a b x - (p b * u) • x ∈ Q) ↔ a z x - (p z * u) • x ∈ Q := by
  refine ⟨fun h ↦ h z, fun h b ↦ ?_⟩
  obtain ⟨r, rfl⟩ := (span_singleton_eq_top_iff A z).mp hz b
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_assoc, mul_smul, ← smul_sub]
  exact Q.smul_mem r h

/-- For an invertible evaluation the test on all sections is equivalent to
testing the normalized operator given by the inverse image of one. -/
theorem Submodule.scalar_iff_normalized
    (a : U →ₗ[A] Module.End A V) (p : U ≃ₗ[A] A) (u : A) (x : V) (Q : Submodule A V) :
    (∀ b, a b x - (p b * u) • x ∈ Q) ↔ a (p.symm 1) x - u • x ∈ Q := by
  have hz : span A {p.symm 1} = ⊤ :=
    p.symm.span_singleton_apply_eq_top_iff.mpr Ideal.span_singleton_one
  simpa using scalar_iff_generator a p.toLinearMap hz u x Q
