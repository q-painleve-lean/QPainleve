/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.FiniteEquations
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# Appending the horizontal equation to a two-term presentation

A parameter describes a map on a lattice and a map where poles are
allowed. The horizontal equation compares the two composites into
the localization. A common denominator and a finite list of linear
equations work simultaneously over all test algebras.
-/

public section

open TensorProduct LinearMap

universe u

namespace Submonoid

variable {R A B P Q M M' N L Z : Type*} [CommRing R] [Semiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N]
    [AddCommGroup L] [Module R L] [Module B L] [IsScalarTower R B L]
    [AddCommGroup Z] [Module R Z] [Module B Z] [IsScalarTower R B Z]

/-- Add finitely many equations to a differential `d` so that, over every
test algebra, a parameter in its kernel solves the enlarged system exactly
when its two maps form a commuting square with `F` and `G`. It suffices that
the difference of the composites be semilinear with finitely generated image.
Only the lattice `L` in the localized target `Z` needs to be projective over
the ground ring. -/
theorem exists_prod_baseChange_apply_eq_zero_iff_horizontal
    [Module.Finite A M] [Module.Projective R L]
    (T : Submonoid B) (j : L →ₗ[B] Z) [IsLocalizedModule T j]
    (hj : (j.restrictScalars R).IsPure) (d : P →ₗ[R] Q)
    (b : P →ₗ[R] M →ₗ[R] N) (c : P →ₗ[R] M' →ₗ[R] Z) (F : M →ₗ[R] M') (G : N →ₗ[R] Z)
    [Module.Finite R (b.compr₂ G - c.compl₁₂ LinearMap.id F).range]
    (σ : A →ₐ[R] B)
    (h : ∀ p, ∀ a : A, ∀ x, G (b p (a • x)) - c p (F (a • x)) =
      σ a • (G (b p x) - c p (F x))) :
    ∃ (n : ℕ) (δ : P →ₗ[R] Fin n → R), ∀ (S : Type u) [CommRing S] [Algebra R S]
      (z : S ⊗[R] P), (d.prod δ).baseChange S z = 0 ↔
        d.baseChange S z = 0 ∧
        (G.baseChange S).comp (b.baseChange₂ S z) = (c.baseChange₂ S z).comp (F.baseChange S) := by
  let f := b.compr₂ G - c.compl₁₂ LinearMap.id F
  obtain ⟨n, δ, hδ⟩ :=
    f.exists_baseChange_apply_eq_zero_iff_of_isLocalizedModule T j hj (σ := σ) h
  refine ⟨n, δ, fun S _ _ z ↦ ?_⟩
  rw [← (TensorProduct.prodRight R S S Q (Fin n → R)).injective.eq_iff, map_zero,
    baseChange_eq_lTensor, TensorProduct.prodRight_lTensor_prod, Prod.mk_eq_zero,
    ← baseChange_eq_lTensor, ← baseChange_eq_lTensor, hδ]
  simp only [f, baseChange₂_sub, baseChange₂_compr₂, baseChange₂_compl₁₂,
    baseChange_id]
  refine and_congr_right' ?_
  let : AddCommGroup (S ⊗[R] M →ₗ[S] S ⊗[R] Z) := inferInstance
  change (G.baseChange S).comp (b.baseChange₂ S z) -
    (c.baseChange₂ S z).comp (F.baseChange S) = 0 ↔ _
  rw [sub_eq_zero]

end Submonoid
