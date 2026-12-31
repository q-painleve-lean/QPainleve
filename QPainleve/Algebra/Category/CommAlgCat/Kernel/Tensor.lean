/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel.LinearPoints
import QPainleve.Algebra.Category.CommAlgCat.LinearPoints.Tensor
import QPainleve.LinearAlgebra.Dual.Kernel.Factorization

/-!
# Lifting tensor-valued operations on solutions

A natural homogeneous test defined only on solutions extends to a linear
map on the variables. The test can have values in any module after base change.
-/

public section

open CategoryTheory Module TensorProduct

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {P : Type v} [AddCommGroup P] [Module R P]
    {Q W : Type*} [AddCommGroup Q] [Module R Q] [AddCommMonoid W] [Module R W]
    [Module.Finite R P] [Projective R P] [Projective R Q] (d : P →ₗ[R] Q)

local notation "C" => (Dual R P ⧸ range d.dualMap)

/-- A natural operation on solutions respecting test-algebra scalars is
induced by a linear map on the original variables. The test-algebra universe
only depends on the variables and the ground ring. -/
theorem exists_baseChange_apply_eq_of_kerBaseChangeFunctor_smul
    (F : ∀ S : CommAlgCat.{max u v} R, ker (d.baseChange S) → S ⊗[R] W)
    (hn : ∀ {S T : CommAlgCat.{max u v} R} (f : S ⟶ T) (x : ker (d.baseChange S)),
      F T (d.kerBaseChangeFunctor.map f x) = f.hom.toLinearMap.rTensor W (F S x))
    (hs : ∀ (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
      F S (s • x) = s • F S x) :
    ∃ a : P →ₗ[R] W, ∀ (S : CommAlgCat.{max u v} R) (x : ker (d.baseChange S)),
      a.baseChange S x.val = F S x := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup R
  let G (S : CommAlgCat.{max u v} R) (x : C →ₗ[R] S) :=
    F S ((d.kerBaseChangeEquivLinearPoints S).symm x)
  obtain ⟨t, ht, _⟩ := QPainleve.existsUnique_rTensor_eq_of_smul G (by
    intro S T f x
    unfold G
    rw [← hn]
    apply congrArg (F T)
    rw [← kerBaseChangeFunctorIsoLinearPoints_inv_app,
      ← kerBaseChangeFunctorIsoLinearPoints_inv_app]
    exact d.kerBaseChangeFunctorIsoLinearPoints.inv.naturality_apply f x)
    (by intro S s x; unfold G; rw [map_smul, hs])
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective W (range d.dualMap).mkQ_surjective t
  refine ⟨dualTensorHom R P W y, fun S x ↦ ?_⟩
  rw [d.dualTensorHom_baseChange_apply_of_mem_ker, ← ht]
  unfold G
  rw [LinearEquiv.symm_apply_apply]

end LinearMap
