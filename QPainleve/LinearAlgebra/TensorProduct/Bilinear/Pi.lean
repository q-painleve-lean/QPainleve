/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-! # Evaluating solutions over a finite product of algebras -/

public section

open Function TensorProduct

variable {R M N V W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] {ι : Type*} (S : ι → Type*)
    [∀ i, CommSemiring (S i)] [∀ i, Algebra R (S i)]

section
variable [Fintype ι] [DecidableEq ι]

/-- Evaluation after extending scalars to a product is componentwise.
The two inputs of the bilinear map may be different modules. -/
theorem TensorProduct.piLeft_baseChange₂_apply (b : M →ₗ[R] V →ₗ[R] W)
    (x : (∀ i, S i) ⊗[R] M) (y : (∀ i, S i) ⊗[R] V) (i : ι) :
    piLeft R W S (b.baseChange₂ (∀ i, S i) x y) i =
      b.baseChange₂ (S i) (piLeft R M S x i) (piLeft R V S y i) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hx']
  | tmul s m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, Pi.add_apply, hy, hy']
    | tmul t v => simp only [LinearMap.baseChange₂_tmul_tmul, piLeft_tmul, Pi.mul_apply]

end

/-- Solutions inducing isomorphisms over each factor give one solution
inducing an isomorphism over the product algebra. -/
theorem LinearMap.exists_bijective_baseChange₂_apply_pi [Finite ι] (d : M →ₗ[R] N)
    (b : M →ₗ[R] V →ₗ[R] W)
    (h : ∀ i, ∃ x ∈ ker (d.baseChange (S i)), Bijective (b.baseChange₂ (S i) x)) :
    ∃ x ∈ ker (d.baseChange (∀ i, S i)), Bijective (b.baseChange₂ (∀ i, S i) x) := by
  classical
  let := Fintype.ofFinite ι
  choose x hx hb using h
  obtain ⟨z, hz⟩ := (piLeft R M S).surjective x
  refine ⟨z, ?_, ?_⟩
  · rw [LinearMap.mem_ker, ← (piLeft R N S).injective.eq_iff, map_zero]
    funext i
    rw [piLeft_baseChange_apply, hz]
    exact LinearMap.mem_ker.mp (hx i)
  · let e := Equiv.piCongrRight fun i ↦ Equiv.ofBijective _ (hb i)
    have he : piLeft R W S ∘ b.baseChange₂ (∀ i, S i) z = e ∘ piLeft R V S := by
      funext y i
      rw [Function.comp_apply, piLeft_baseChange₂_apply, hz]
      rfl
    rw [← Bijective.of_comp_iff' (piLeft R W S).bijective, he]
    exact e.bijective.comp (piLeft R V S).bijective
