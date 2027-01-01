/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.FiniteEquations
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Finite equations for semilinear incidence

The source bound need only be finite over its acting algebra and the
target quotient may have infinite rank over the ground ring. The equations
are valid for parameters over any test algebra, without a flatness
hypothesis on that algebra or a finiteness hypothesis on the ambient modules.
-/

public section

open TensorProduct Submodule

universe u

variable {R P : Type*} [CommRing R] [AddCommMonoid P] [Module R P]

namespace LinearMap

variable {A B M N : Type*} [Semiring A] [Algebra R A] [Ring B] [Algebra R B]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]

/-- Restrict a family to an algebra-finite source bound and test its
projection to the target quotient by finitely many scalar equations.
Only the projected maps need to be semilinear on the source bound, and
only their range needs to be finite over the ground ring. -/
theorem exists_baseChange_apply_eq_zero_iff_map_le_of_semilinear
    (b : P →ₗ[R] M →ₗ[R] N) (U : Submodule A M) (V : Submodule B N)
    [Module.Finite A U] [Module.Projective R (N ⧸ V)]
    [Module.Finite R ((b.compl₁₂ LinearMap.id (U.subtype.restrictScalars R)).compr₂
      (V.mkQ.restrictScalars R)).range] {σ : A →ₐ[R] B}
    (h : ∀ p, ∀ a : A, ∀ x ∈ U, V.mkQ (b p (a • x)) = σ a • V.mkQ (b p x)) :
    ∃ (n : ℕ) (δ : P →ₗ[R] Fin n → R), ∀ (S : Type u) [CommRing S] [Algebra R S]
      (z : S ⊗[R] P), δ.baseChange S z = 0 ↔
        ((U.restrictScalars R).baseChange S).map (b.baseChange₂ S z) ≤
          (V.restrictScalars R).baseChange S := by
  let i := U.subtype.restrictScalars R
  let q := V.mkQ.restrictScalars R
  let f := (b.compl₁₂ LinearMap.id i).compr₂ q
  have hf (p) (a : A) (x : U) : f p (a • x) = σ a • f p x :=
    h p a x x.property
  obtain ⟨n, δ, hδ⟩ := f.exists_baseChange_apply_eq_zero_iff_of_semilinear.{u} hf
  refine ⟨n, δ, fun S _ _ z ↦ ?_⟩
  rw [hδ]
  dsimp only [f]
  rw [baseChange₂_compr₂, baseChange₂_compl₁₂, LinearMap.baseChange_id]
  change ((V.restrictScalars R).mkQ.baseChange S).comp
    ((b.baseChange₂ S z).comp ((U.restrictScalars R).subtype.baseChange S)) = 0 ↔ _
  rw [← range_le_ker_iff, range_comp, range_baseChange, range_subtype,
    ker_baseChange_of_surjective S _ (V.restrictScalars R).mkQ_surjective, ker_mkQ]

end LinearMap

namespace QPainleve

open LinearMap

variable {ι : Type*} [Finite ι] {A B : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Ring (B i)] [∀ i, Algebra R (B i)] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module (A i) (M i)]
    [∀ i, IsScalarTower R (A i) (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module (B i) (N i)]
    [∀ i, IsScalarTower R (B i) (N i)]

/-- Simultaneous incidence for a finite collection of bounds, with
a separate finite block of equations and acting algebras for each index. -/
theorem exists_baseChange_apply_eq_zero_iff_forall_map_le_of_semilinear
    (U : ∀ i, Submodule (A i) (M i)) (V : ∀ i, Submodule (B i) (N i))
    [∀ i, Module.Finite (A i) (U i)] [∀ i, Module.Projective R (N i ⧸ V i)]
    (b : ∀ i, P →ₗ[R] M i →ₗ[R] N i)
    [∀ i, Module.Finite R (((b i).compl₁₂ LinearMap.id
      ((U i).subtype.restrictScalars R)).compr₂ ((V i).mkQ.restrictScalars R)).range]
    {σ : ∀ i, A i →ₐ[R] B i}
    (h : ∀ i p, ∀ a : A i, ∀ x ∈ U i,
      (V i).mkQ (b i p (a • x)) = σ i a • (V i).mkQ (b i p x)) :
    ∃ (n : ι → ℕ) (δ : P →ₗ[R] ∀ i, Fin (n i) → R),
      ∀ (S : Type u) [CommRing S] [Algebra R S] (z : S ⊗[R] P),
        δ.baseChange S z = 0 ↔ ∀ i,
          (((U i).restrictScalars R).baseChange S).map ((b i).baseChange₂ S z) ≤
            ((V i).restrictScalars R).baseChange S := by
  choose n a ha using fun i ↦
    (b i).exists_baseChange_apply_eq_zero_iff_map_le_of_semilinear.{u} (U i) (V i) (h i)
  refine ⟨n, LinearMap.pi a, fun S _ _ z ↦ ?_⟩
  simp_rw [← ha]
  simpa only [zero_tmul, baseChange_eq_lTensor] using
    lTensor_pi_eq_tmul_iff a z (0 : S) (fun _ ↦ 0)

end QPainleve
