/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Laurent-linear comparison of two extensions of scalars

Two coefficient extensions of a module are Laurent-linearly equivalent
if the same operator on the source induces multiplication by the
Laurent variable on both extensions. This requires no inverse operator
on the source. Maps into arbitrary Laurent modules also extend.
-/

public noncomputable section

open LaurentPolynomial

namespace IsBaseChange

variable {R S M N P : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module S[T;T⁻¹] N] [IsScalarTower S S[T;T⁻¹] N]
    [AddCommMonoid P] [Module R P] [Module S P] [IsScalarTower R S P]
    {f : M →ₗ[R] N} {g : M →ₗ[R] P} (hf : IsBaseChange S f)
    {u : M → M} (hT : ∀ x, f (u x) = (T 1 : S[T;T⁻¹]) • f x)

section

variable {A : Type*} [Semiring A] [Algebra S A] [Module A P] [IsScalarTower S A P]
    (σ : S[T;T⁻¹] →ₐ[S] A) (hσ : ∀ x, g (u x) = σ (T 1) • g x)

/-- A coefficient-linear lift respects a Laurent algebra map once it carries
the source operator to the image of the variable on generators. -/
def laurentLiftₛₗ : N →ₛₗ[σ.toRingHom] P where
  __ := (hf.lift g).toAddMonoidHom
  map_smul' := (hf.lift g).map_smul_of_map_T_one_smul σ (by
    intro x
    induction x using hf.inductionOn with
    | tmul m => rw [← hT, lift_eq, lift_eq, hσ]
    | smul s n ih => rw [smul_comm, map_smul, ih, map_smul, smul_comm]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add])

@[simp↓] theorem laurentLiftₛₗ_restrictScalars :
    (hf.laurentLiftₛₗ hT σ hσ).restrictScalarsₛₗ (τ := RingHom.id S) σ.commutes = hf.lift g := by
  ext x
  erw [LinearMap.restrictScalarsₛₗ_apply]
  rfl

@[simp↓] theorem laurentLiftₛₗ_apply (x : M) :
    hf.laurentLiftₛₗ hT σ hσ (f x) = g x := hf.lift_eq g x

/-- A semilinear extension is unique as soon as its values on the original
coefficient module are fixed. -/
theorem eq_laurentLiftₛₗ_iff (G : N →ₛₗ[σ.toRingHom] P) :
    G = hf.laurentLiftₛₗ hT σ hσ ↔ ∀ x, g x = G (f x) := by
  refine ⟨fun h x ↦ by rw [h, laurentLiftₛₗ_apply], fun h ↦ ?_⟩
  exact LinearMap.ext_on_range
    (Submodule.span_eq_top_of_span_eq_top S _ _ hf.span_range_eq_top)
    fun x ↦ by rw [laurentLiftₛₗ_apply, h]

/-- Bijectivity of the lift depends only on the underlying coefficient
extension, even if the Laurent algebra map is not invertible. -/
theorem bijective_laurentLiftₛₗ_iff :
    Function.Bijective (hf.laurentLiftₛₗ hT σ hσ) ↔ IsBaseChange S g :=
  hf.bijective_iff_of_comp_eq (hf.lift g) (hf.lift_eq g)

end

variable [Module S[T;T⁻¹] P] [IsScalarTower S S[T;T⁻¹] P]
    (hU : ∀ x, g (u x) = (T 1 : S[T;T⁻¹]) • g x)

/-- Extend a map commuting with the variable along a base change. -/
def laurentLift : N →ₗ[S[T;T⁻¹]] P :=
  hf.laurentLiftₛₗ hT (AlgHom.id _ _) hU

@[simp] theorem laurentLift_restrictScalars :
    (hf.laurentLift hT hU).restrictScalars S = hf.lift g := by rfl

@[simp] theorem laurentLift_apply (x : M) :
    hf.laurentLift hT hU (f x) = g x := hf.lift_eq g x

variable (hg : IsBaseChange S g)

/-- The unique Laurent identification of two coefficient extensions
respecting their structure maps. -/
def laurentEquiv : N ≃ₗ[S[T;T⁻¹]] P :=
  LinearEquiv.ofBijective (hf.laurentLift hT hU)
    ((hf.bijective_laurentLiftₛₗ_iff hT (AlgHom.id _ _) hU).mpr hg)

@[simp] theorem laurentEquiv_toLinearMap :
    (hf.laurentEquiv hT hU hg).toLinearMap = hf.laurentLift hT hU := by rfl

@[simp] theorem laurentEquiv_apply (x : M) :
    hf.laurentEquiv hT hU hg (f x) = g x := hf.laurentLift_apply hT hU x

@[simp] theorem laurentEquiv_symm_apply (x : M) :
    (hf.laurentEquiv hT hU hg).symm (g x) = f x :=
  (hf.laurentEquiv hT hU hg).symm_apply_eq.mpr (hf.laurentEquiv_apply hT hU hg x).symm

end IsBaseChange
