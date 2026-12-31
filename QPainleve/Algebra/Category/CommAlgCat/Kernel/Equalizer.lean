/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Lift
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import QPainleve.LinearAlgebra.TensorProduct.Kernel.FiniteEquations
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Prod

/-!
# Finite equations for the equalizer of two solution maps

The original variables are retained. The new equations are imposed by a
single finite list over the ground ring, even when neither solution
module commutes with extension of scalars.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Module TensorProduct

universe u v w

namespace LinearMap

section

variable {R : Type u} [CommRing R] {M M' : Type v} {N N' : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')
    (τ σ : d.kerBaseChangeFunctor.{w} ⟶ d'.kerBaseChangeFunctor)

/-- An exact pointwise test for the extra equations gives the universal
property of the equalizer, with its given inclusion into the original system. -/
theorem exists_isLimit_fork_kerBaseChangeFunctorProdι_of_iff
    {P : Type*} [AddCommMonoid P] [Module R P] (a : M →ₗ[R] P)
    (h : ∀ (S : CommAlgCat.{w} R) (x : ker (d.baseChange S)),
      (d.prod a).baseChange S x.val = 0 ↔ τ.app S x = σ.app S x) :
    ∃ e : d.kerBaseChangeFunctorProdι a ≫ τ = d.kerBaseChangeFunctorProdι a ≫ σ,
      Nonempty (IsLimit (Fork.ofι _ e)) := by
  have e : d.kerBaseChangeFunctorProdι a ≫ τ = d.kerBaseChangeFunctorProdι a ≫ σ := by
    refine NatTrans.ext (funext fun S ↦ ConcreteCategory.ext_apply fun x ↦ ?_)
    apply (h S ((d.kerBaseChangeFunctorProdι a).app S x)).mp
    rw [coe_kerBaseChangeFunctorProdι_app d a S x]
    exact mem_ker.mp (x : ker ((d.prod a).baseChange S)).property
  refine ⟨e, ⟨evaluationJointlyReflectsLimits _ fun S ↦
    (isLimitMapConeForkEquiv _ e).symm (Types.typeEqualizerOfUnique _ _ ?_)⟩⟩
  intro x hx
  let y : ker (d.baseChange S) := x
  have ha := ((d.prod_baseChange_apply_eq_zero_iff a S _).mp ((h S y).mpr hx)).2
  obtain ⟨z, hz⟩ := (d.mem_range_kerBaseChangeFunctorProdι_app a S y).mpr ha
  exact ⟨z, hz, fun w hw ↦ d.kerBaseChangeFunctorProdι_app_injective a S (hw.trans hz.symm)⟩

end

section

variable {R : Type u} [CommRing R] {M M' : Type v} {N N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')

/-- For maps already given by squares, finite generation of the image
of the difference on variables suffices. Only the target of that
difference needs to be projective. -/
theorem exists_prod_baseChange_eq_zero_iff_kerBaseChangeFunctorMap_app_eq
    [Projective R M'] {a a' : M →ₗ[R] M'} {b b' : N →ₗ[R] N'}
    (h : b ∘ₗ d = d' ∘ₗ a) (h' : b' ∘ₗ d = d' ∘ₗ a')
    [Module.Finite R (a - a').range] :
    ∃ (n : ℕ) (δ : M →ₗ[R] Fin n → R), ∀ (S : CommAlgCat.{w} R)
      (x : ker (d.baseChange S)), (d.prod δ).baseChange S x.val = 0 ↔
        (kerBaseChangeFunctorMap h).app S x = (kerBaseChangeFunctorMap h').app S x := by
  obtain ⟨n, δ, hδ⟩ := (a - a').exists_ker_baseChange_eq_of_projective.{w}
  refine ⟨n, δ, fun S x ↦ ?_⟩
  rw [prod_baseChange_apply_eq_zero_iff, mem_ker.mp x.property, eq_self, true_and,
    ← mem_ker, hδ, mem_ker, baseChange_sub, LinearMap.sub_apply, sub_eq_zero,
    ← coe_kerBaseChangeFunctorMap_app h S x, ← coe_kerBaseChangeFunctorMap_app h' S x]
  exact Subtype.val_inj

end

variable {R : Type u} [CommRing R] {M M' : Type v} {N N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')
    (τ σ : d.kerBaseChangeFunctor.{max u v} ⟶ d'.kerBaseChangeFunctor)
variable [Module.Finite R M] [Projective R M] [Projective R N]
    [Module.Finite R M'] [Projective R M']
    (hτ : ∀ (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
      τ.app S (s • x) = s • (show ker (d'.baseChange S) from τ.app S x))
    (hσ : ∀ (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
      σ.app S (s • x) = s • (show ker (d'.baseChange S) from σ.app S x))

include hτ hσ in
/-- Append a fixed finite set of linear equations for agreement of two
scalar-compatible transformations on solutions over all test algebras.
The target equations may take values in an arbitrary module. -/
theorem exists_prod_baseChange_eq_zero_iff_app_eq :
    ∃ (n : ℕ) (δ : M →ₗ[R] Fin n → R), ∀ (S : CommAlgCat.{max u v} R)
      (x : ker (d.baseChange S)), (d.prod δ).baseChange S x.val = 0 ↔ τ.app S x = σ.app S x := by
  -- Forget the target equations before lifting the transformations.
  let z : M' →ₗ[R] M' := 0
  have hz : (0 : N' →ₗ[R] M') ∘ₗ d' = z ∘ₗ id := by simp [z]
  let i := kerBaseChangeFunctorMap.{max u v} hz
  have hi (S : CommAlgCat.{max u v} R) : Function.Injective (i.app S) := by
    intro x y he
    have e := congrArg Subtype.val he
    rw [coe_kerBaseChangeFunctorMap_app hz S x, coe_kerBaseChangeFunctorMap_app hz S y,
      baseChange_id, id_apply, id_apply] at e
    exact Subtype.ext e
  obtain ⟨a, b, h, he⟩ := (d.exists_kerBaseChangeFunctorMap_eq_iff_smul z (τ ≫ i)).mpr (by
    intro S s x
    exact (congrArg (i.app S) (hτ S s x)).trans
      (kerBaseChangeFunctorMap_app_smul hz S s (τ.app S x)))
  obtain ⟨a', b', h', he'⟩ := (d.exists_kerBaseChangeFunctorMap_eq_iff_smul z (σ ≫ i)).mpr (by
    intro S s x
    exact (congrArg (i.app S) (hσ S s x)).trans
      (kerBaseChangeFunctorMap_app_smul hz S s (σ.app S x)))
  obtain ⟨n, δ, hδ⟩ :=
    d.exists_prod_baseChange_eq_zero_iff_kerBaseChangeFunctorMap_app_eq z h h'
  refine ⟨n, δ, fun S x ↦ ?_⟩
  rw [hδ, he, he']
  exact (hi S).eq_iff

include hτ hσ in
/-- The equalizer is itself a solution functor with the same variables.
Its inclusion is the map forgetting the appended equations. -/
theorem exists_isLimit_fork_kerBaseChangeFunctorProdι :
    ∃ (n : ℕ) (δ : M →ₗ[R] Fin n → R)
      (e : d.kerBaseChangeFunctorProdι δ ≫ τ = d.kerBaseChangeFunctorProdι δ ≫ σ),
      Nonempty (IsLimit (Fork.ofι _ e)) := by
  obtain ⟨n, δ, h⟩ := d.exists_prod_baseChange_eq_zero_iff_app_eq d' τ σ hτ hσ
  exact ⟨n, δ, d.exists_isLimit_fork_kerBaseChangeFunctorProdι_of_iff d' τ σ δ h⟩

end LinearMap
