/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
public import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-! # Evaluating solutions over a finite product of algebras -/

public section

open Function TensorProduct

universe u

variable {R M N V W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] {ι : Type*} (S : ι → Type*)
    [∀ i, CommSemiring (S i)] [∀ i, Algebra R (S i)]

section
variable [Fintype ι] [DecidableEq ι]

/-- Under distribution of tensor products over a finite product, extending
a linear map to the product ring acts by the extensions to the factors. -/
theorem TensorProduct.piLeft_baseChange_apply (d : M →ₗ[R] N)
    (x : (∀ i, S i) ⊗[R] M) (i : ι) :
    piLeft R N S (d.baseChange (∀ i, S i) x) i = d.baseChange (S i) (piLeft R M S x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul s m => simp only [LinearMap.baseChange_tmul, piLeft_tmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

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

/-- Package isomorphisms on the members of a finite principal cover as a
single isomorphism over a faithfully flat finitely presented algebra. -/
theorem LinearMap.exists_fppf_bijective_baseChange₂_apply_of_exists_finset
    (d : M →ₗ[R] N) (b : M →ₗ[R] V →ₗ[R] W) (S : Type u) [CommRing S] [Algebra R S]
    (h : ∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧ ∀ r ∈ s,
      ∃ x ∈ ker (d.baseChange (Localization.Away r)),
        Bijective (b.baseChange₂ (Localization.Away r) x)) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Algebra R T)
      (_ : IsScalarTower R S T), Module.FaithfullyFlat S T ∧ Algebra.FinitePresentation S T ∧
        ∃ x ∈ ker (d.baseChange T), Bijective (b.baseChange₂ T x) := by
  obtain ⟨s, hs, h⟩ := h
  let A : s → Type u := fun r ↦ Localization.Away r.val
  obtain ⟨hf, hp⟩ := AlgHom.faithfullyFlat_finitePresentation_pi_localizationAway S s hs
  refine ⟨∀ r, A r, inferInstance, inferInstance, inferInstance, inferInstance,
    RingHom.faithfullyFlat_algebraMap_iff.mp hf, RingHom.finitePresentation_algebraMap.mp hp,
    ?_⟩
  exact d.exists_bijective_baseChange₂_apply_pi A b fun r ↦ h r r.property
