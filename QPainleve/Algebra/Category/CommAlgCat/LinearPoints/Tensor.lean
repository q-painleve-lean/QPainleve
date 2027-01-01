/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
import TauCeti.Algebra.DualNumber.TensorProduct
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.TrivSqZeroExt.Semilinear

/-!
# Scalar-compatible operations on linear points

A natural operation taking an R-linear map `M → S` to an element of
`S ⊗[R] W` and respecting S-scalars is evaluation of a unique tensor.
The test over the square-zero extension of R by M works even for modules
with too few linear functionals to separate points.
-/

public section

open scoped CategoryTheory
open LinearMap TensorProduct TrivSqZeroExt

universe u v

namespace QPainleve

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {W : Type*} [AddCommMonoid W] [Module R W]

/-- A natural homogeneous operation on linear points is represented by a tensor.
No additivity assumption on the operation is needed. -/
theorem existsUnique_rTensor_eq_of_smul
    (F : ∀ S : CommAlgCat.{max u v} R, (M →ₗ[R] S) → S ⊗[R] W)
    (hn : ∀ {S T : CommAlgCat.{max u v} R} (f : S ⟶ T) (x : M →ₗ[R] S),
      F T (f.hom.toLinearMap ∘ₗ x) = f.hom.toLinearMap.rTensor W (F S x))
    (hs : ∀ (S : CommAlgCat.{max u v} R) (s : S) (x : M →ₗ[R] S), F S (s • x) = s • F S x) :
    ∃! t : M ⊗[R] W, ∀ (S : CommAlgCat.{max u v} R) (x : M →ₗ[R] S), F S x = x.rTensor W t := by
  let : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  let : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  -- Evaluate at the inclusion of the square-zero ideal and take its M-component.
  let A := CommAlgCat.of R (TrivSqZeroExt R M)
  let u := inrHom R M
  let p := sndHom R M
  refine ⟨p.rTensor W (F A u), ?_, fun t ht ↦ ?_⟩
  · intro S x
    -- Compare two maps to the dual numbers over S. The image of u is ε times x.
    let B := CommAlgCat.of R (TrivSqZeroExt S S)
    let i := inlAlgHom R S S
    let e : TrivSqZeroExt S S := TrivSqZeroExt.inr (1 : S)
    let q := (sndHom S S).restrictScalars R
    let y : M →ₛₗ[(Algebra.ofId R S).toRingHom] S :=
      x.toSemilinearMapOfCompHom fun r s ↦ Algebra.smul_def r s
    have hy : ⇑y = ⇑x := LinearMap.coe_toSemilinearMapOfCompHom x (fun r s ↦ Algebra.smul_def r s)
    let f := (Algebra.ofId R S).trivSqZeroExtMapAlgHom y
    have hfu : f.toLinearMap ∘ₗ u = e • (i.toLinearMap ∘ₗ x) := by
      ext1 m
      change f (TrivSqZeroExt.inr m) = TrivSqZeroExt.inr (1 : S) * TrivSqZeroExt.inl (x m)
      rw [mul_comm, inl_mul_inr, smul_eq_mul, mul_one]
      simp only [f, AlgHom.trivSqZeroExtMapAlgHom_apply, fst_inr, map_zero, inl_zero, zero_add,
        snd_inr, hy]
    have hqf : q ∘ₗ f.toLinearMap = x ∘ₗ p := by
      ext a
      change (f a).snd = x a.snd
      simp only [f, AlgHom.snd_trivSqZeroExtMapAlgHom, hy]
    have hqe (z : S ⊗[R] W) : q.rTensor W (e • i.toLinearMap.rTensor W z) = z :=
      TauCeti.rTensor_sndHom_eps_smul_rTensor_inlAlgHom z
    have h : F B (f.toLinearMap ∘ₗ u) = f.toLinearMap.rTensor W (F A u) :=
      hn (CommAlgCat.ofHom f) u
    rw [hfu, hs, show F B (i.toLinearMap ∘ₗ x) = i.toLinearMap.rTensor W (F S x)
      from hn (CommAlgCat.ofHom i) x] at h
    rw [← hqe (F S x), h, ← comp_apply, ← rTensor_comp, hqf, rTensor_comp, comp_apply]
  · rw [ht]
    exact (TrivSqZeroExt.rTensor_sndHom_rTensor_inrHom_self t).symm

end QPainleve
