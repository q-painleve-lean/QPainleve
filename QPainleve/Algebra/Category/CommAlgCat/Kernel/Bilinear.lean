/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Lift
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Lift

/-! # Bilinear representatives for operators on solutions -/

public section

open CategoryTheory Module TensorProduct

universe u v

namespace LinearMap

/-- Operators on the solutions of a linear system come from a single bilinear
map on all variables if they are natural in the test algebra and homogeneous
of degree one in the solution. Neither additivity in the solution
nor finiteness or projectivity of the target is required. -/
theorem exists_baseChange₂_eq_of_kerBaseChangeFunctor_smul
    {R : Type u} [CommRing R] {P W : Type v} {Q V : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [Module.Finite R P] [Projective R P] [Projective R Q] [Projective R V]
    (d : P →ₗ[R] Q)
    (y : ∀ S : CommAlgCat.{max u v} R, ker (d.baseChange S) → S ⊗[R] V →ₗ[S] S ⊗[R] W)
    (hn : ∀ {S T : CommAlgCat.{max u v} R} (f : S ⟶ T) (x : ker (d.baseChange S)) (v : V),
      y T (d.kerBaseChangeFunctor.map f x) (1 ⊗ₜ[R] v) =
        f.hom.toLinearMap.rTensor W (y S x (1 ⊗ₜ[R] v)))
    (hs : ∀ (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
      y S (s • x) = s • y S x) :
    ∃ b : P →ₗ[R] V →ₗ[R] W, ∀ (S : CommAlgCat.{max u v} R) (x : ker (d.baseChange S)),
      b.baseChange₂ S x.val = y S x := by
  let I := Σ S : CommAlgCat.{max u v} R, ker (d.baseChange S)
  suffices ∃ b : P →ₗ[R] V →ₗ[R] W, ∀ i : I, b.baseChange₂ i.1 i.2.val = y i.1 i.2 by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, fun S x ↦ hb ⟨S, x⟩⟩
  apply exists_baseChange₂_eq_of_forall_exists_baseChange_apply
    (fun i : I ↦ (i.1 : Type _)) (fun i ↦ i.2.val) (fun i ↦ y i.1 i.2)
  intro v
  let z : W →ₗ[R] W := 0
  let τ : d.kerBaseChangeFunctor.{max u v} ⟶ z.kerBaseChangeFunctor := {
    app := fun S ↦ ↾fun x ↦ ⟨y S x (1 ⊗ₜ[R] v), by simp [z]⟩
    naturality := fun _ _ f ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext (hn f x v) }
  obtain ⟨a, b, hab, hτ⟩ := (d.exists_kerBaseChangeFunctorMap_eq_iff_smul z τ).mpr (by
    intro S s x
    apply Subtype.ext
    change y S (s • x) (1 ⊗ₜ[R] v) = s • y S x (1 ⊗ₜ[R] v)
    rw [hs, LinearMap.smul_apply])
  refine ⟨a, fun i ↦ ?_⟩
  rw [← coe_kerBaseChangeFunctorMap_app hab i.1 i.2, hτ]
  rfl

end LinearMap
