/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Defs
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Affine filtrations by weight modules

The full image of each bilinear action determines the target step. At a
boundary with an invertible evaluation, the scalar test recovers the action
of the normalized section without choosing a frame for the other weights.
-/

public section

open Submodule

namespace QPainleve.ToricQConnection

universe w

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

variable {ι Λ : Type*} [Fintype ι] {L : Λ → Type*}
    [∀ l, AddCommMonoid (L l)] [∀ l, Module R (L l)]
    (a : ∀ l, L l →ₗ[R] Module.End R M) (wgt : Λ → ι → ℤ)
    (β : ι → Λ) (p : ∀ i, L (β i) →ₗ[R] R)
    (d : ι → ℤ) (q : Rˣ) (P : ι → ℤ → Submodule R M)

/-- Intrinsic affine conditions. The modules L, action a and boundary
evaluations p are independent inputs. Their multiplication laws and
invertibility as modules belong to the algebra, outside this predicate. -/
structure HasWeightFiltration : Prop extends UniversalSteps.{w} d P where
  homogeneous : ∀ l i n, map₂ (a l) ⊤ (P i n) = P i (n + wgt l i)
  scalar : ∀ i (n : ℤ), ∀ x ∈ P i n, ∀ b : L (β i),
    a (β i) b x - (p i b * ↑(q ^ n)) • x ∈ P i (n + 1)

namespace HasWeightFiltration

section Scalar

variable {A U V : Type*} [CommSemiring A] [AddCommMonoid U] [Module A U]
    [AddCommGroup V] [Module A V]

/-- A generator over a chart suffices for the scalar test. Even a general
linear evaluation is allowed in this version. -/
theorem scalar_iff_generator
    (a : U →ₗ[A] Module.End A V) (p : U →ₗ[A] A)
    {z : U} (hz : span A {z} = ⊤) (u : A) (x : V) (Q : Submodule A V) :
    (∀ b, a b x - (p b * u) • x ∈ Q) ↔ a z x - (p z * u) • x ∈ Q := by
  refine ⟨fun h ↦ h z, fun h b ↦ ?_⟩
  obtain ⟨r, rfl⟩ := (span_singleton_eq_top_iff A z).mp hz b
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_assoc, mul_smul, ← smul_sub]
  exact Q.smul_mem r h

/-- For an invertible evaluation the test on all sections is equivalent to
testing the normalized operator given by the inverse image of one. -/
theorem scalar_iff_normalized
    (a : U →ₗ[A] Module.End A V) (p : U ≃ₗ[A] A) (u : A) (x : V) (Q : Submodule A V) :
    (∀ b, a b x - (p b * u) • x ∈ Q) ↔ a (p.symm 1) x - u • x ∈ Q := by
  have hz : span A {p.symm 1} = ⊤ :=
    p.symm.span_singleton_apply_eq_top_iff.mpr Ideal.span_singleton_one
  simpa using scalar_iff_generator a p.toLinearMap hz u x Q

end Scalar

variable {a wgt β p d q P}

/-- This comparison is applied on a chart carrying generators z. The
global predicate has no such argument and requires no chosen origin. -/
theorem iff_chart (z : ∀ l, L l) (hz : ∀ l, span R {z l} = ⊤)
    (t : ι → Rˣ) (ht : ∀ i, p i (z (β i)) = (t i : R)) :
    HasWeightFiltration.{w} a wgt β p d q P ↔
      HasToricFiltration.{w} (fun l ↦ a l (z l)) wgt (fun i ↦ a (β i) (z (β i))) d q t P := by
  constructor
  · intro h
    refine { h.toUniversalSteps with homogeneous := ?_, scalar := ?_ }
    · intro l i n
      rw [← h.homogeneous, ← hz l, map₂_span_singleton_eq_map]
    · intro i n x hx
      rw [Units.val_mul, ← ht]
      exact h.scalar i n x hx _
  · intro h
    refine ⟨h.toUniversalSteps, ?_, ?_⟩
    · intro l i n
      rw [← hz l, map₂_span_singleton_eq_map, h.homogeneous]
    · intro i n x hx
      apply (scalar_iff_generator _ _ (hz (β i)) _ _ _).mpr
      rw [ht, ← Units.val_mul]
      exact h.scalar i n x hx

end HasWeightFiltration

end QPainleve.ToricQConnection
