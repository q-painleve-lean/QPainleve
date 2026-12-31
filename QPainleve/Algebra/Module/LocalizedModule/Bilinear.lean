/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-! # Clearing a family of semilinear maps into a localization -/

public section

namespace IsLocalizedModule

variable {R A B P M N Z : Type*} [CommSemiring R] [Semiring A] [CommSemiring B]
    [Algebra R B] [AddCommMonoid P] [Module R P] [AddCommMonoid M] [Module R M] [Module A M]
    [AddCommMonoid N] [Module B N] [AddCommMonoid Z] [Module B Z] [Module R Z]
    [IsScalarTower R B Z] (T : Submonoid B) (j : N →ₗ[B] Z) [IsLocalizedModule T j]
    {σ : A → B} {f : P →ₗ[R] M →ₗ[R] Z}
    (h : ∀ p, ∀ a : A, ∀ x, f p (a • x) = σ a • f p x)

include h

/-- One denominator clears the values of a whole family. The image of the family
is finite over the base and the argument module only needs to be finite
over its own scalar ring. -/
theorem exists_forall_isInteger_smul_of_semilinear [Module.Finite R f.range] [Module.Finite A M] :
    ∃ t : T, ∀ p x, IsInteger j ((t : B) • f p x) := by
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := f.range)
  obtain ⟨l, w, hw⟩ := Module.Finite.exists_fin (R := A) (M := M)
  obtain ⟨t, ht⟩ := exist_integer_multiples_of_finite T j
    (fun i : Fin k × Fin l ↦ f.range.subtype (v i.1) (w i.2))
  refine ⟨t, fun p x ↦ ?_⟩
  suffices ∀ g : f.range, IsInteger j ((t : B) • f.range.subtype g x) from
    this (f.rangeRestrict p)
  intro g
  have hp : g ∈ Submodule.span R (Set.range v) := by rw [hv]; exact Submodule.mem_top
  induction hp using Submodule.closure_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]; exact isInteger_zero _
  | add y z _ _ hy hz =>
    rw [map_add, LinearMap.add_apply, smul_add]
    exact isInteger_add j hy hz
  | smul_mem a y hy =>
    rw [map_smul, LinearMap.smul_apply, ← algebraMap_smul B a, smul_comm]
    apply isInteger_smul j
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨p, hp⟩ := (v i).property
    have hx : x ∈ Submodule.span A (Set.range w) := by rw [hw]; exact Submodule.mem_top
    induction hx using Submodule.closure_induction with
    | zero => rw [map_zero, smul_zero]; exact isInteger_zero _
    | add y z _ _ hy hz =>
      rw [map_add, smul_add]
      exact isInteger_add j hy hz
    | smul_mem a y hy =>
      have hi : f.range.subtype (v i) = f p := hp.symm
      rw [hi, h, ← hi, smul_comm]
      apply isInteger_smul j
      obtain ⟨k, rfl⟩ := hy
      exact ht (i, k)

variable [Module R N] [IsScalarTower R B N]

/-- An injective localization lets one lift the cleared family as a
bilinear map. Its semilinearity is preserved by cancellation. -/
theorem exists_compr₂_eq_lsmul_of_semilinear [Module.Finite R f.range] [Module.Finite A M]
    (hj : Function.Injective j) :
    ∃ (t : T) (g : P →ₗ[R] M →ₗ[R] N),
      g.compr₂ (j.restrictScalars R) = f.compr₂ (Algebra.lsmul R R Z (t : B)) ∧
      ∀ p, ∀ a : A, ∀ x, g p (a • x) = σ a • g p x := by
  obtain ⟨t, ht⟩ := exists_forall_isInteger_smul_of_semilinear T j h
  let d := f.compr₂ (Algebra.lsmul R R Z (t : B))
  have hd (p x) : d p x ∈ LinearMap.range (j.restrictScalars R) := ht p x
  let g := d.codRestrict₂ (j.restrictScalars R) hj hd
  have he (p x) : j (g p x) = (t : B) • f p x :=
    LinearMap.codRestrict₂_apply d _ hj hd p x
  refine ⟨t, g, LinearMap.ext fun p ↦ LinearMap.ext (he p), fun p a x ↦ hj ?_⟩
  rw [map_smul j, he, he, h, smul_comm]

end IsLocalizedModule
