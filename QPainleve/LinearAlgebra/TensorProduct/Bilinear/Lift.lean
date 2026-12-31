/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Basic
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Lifting families of operators to a bilinear map -/

public section

open TensorProduct

namespace LinearMap

/-- Suppose a family of operators over test algebras can be evaluated on each
vector by extending some linear map from the parameter module. If the source
of the operators is projective, a single bilinear map gives all the operators.
The test parameters need not span the parameter module. -/
theorem exists_baseChange₂_eq_of_forall_exists_baseChange_apply
    {R P V W : Type*} [CommSemiring R] [AddCommMonoid P] [Module R P]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [Module.Projective R V]
    {ι : Type*} (S : ι → Type*) [∀ i, CommSemiring (S i)] [∀ i, Algebra R (S i)]
    (x : ∀ i, S i ⊗[R] P) (y : ∀ i, S i ⊗[R] V →ₗ[S i] S i ⊗[R] W)
    (h : ∀ v : V, ∃ a : P →ₗ[R] W, ∀ i, a.baseChange (S i) (x i) = y i (1 ⊗ₜ[R] v)) :
    ∃ b : P →ₗ[R] V →ₗ[R] W, ∀ i, b.baseChange₂ (S i) (x i) = y i := by
  let f : (P →ₗ[R] W) →ₗ[R] ∀ i, S i ⊗[R] W :=
    pi fun i ↦ (baseChangeHom R (S i) P W).flip (x i)
  let g : V →ₗ[R] ∀ i, S i ⊗[R] W :=
    pi fun i ↦ (y i).restrictScalars R ∘ₗ TensorProduct.mk R (S i) V 1
  obtain ⟨c, hc⟩ := TauCeti.exists_comp_eq_of_range_le (a := g) (b := f) (by
    rintro _ ⟨v, rfl⟩
    obtain ⟨a, ha⟩ := h v
    exact ⟨a, funext ha⟩)
  refine ⟨c.flip, fun i ↦ LinearMap.ext_one_tmul fun v ↦ ?_⟩
  have hv : (c v).baseChange (S i) (x i) = y i (1 ⊗ₜ[R] v) :=
    congrFun (LinearMap.congr_fun hc v) i
  rw [← flip_apply, flip_baseChange₂, flip_flip, baseChange₂_tmul, one_smul, hv]

end LinearMap
