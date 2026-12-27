/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of twisted monoid algebras

A coefficient map preserving the two factor sets transports every finite
character expansion coefficient by coefficient. The extension of scalars
is an algebra equivalence over the new base.
-/

public noncomputable section

open TensorProduct

namespace TauCeti.TwistedMonoidAlgebra

variable {R S T G : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T] [Monoid G]
  (α : G → G → Rˣ) (β : G → G → Sˣ) [IsFactorSet α] [IsFactorSet β]

/-- Ring maps are determined by scalars and twisted monoid elements. -/
theorem ringHom_ext {B : Type*} [Semiring B] {f g : twistedMonoidAlgebra R G α →+* B}
    (hr : ∀ a, f (algebraMap R _ a) = g (algebraMap R _ a))
    (hz : ∀ m, f (of m) = g (of m)) : f = g := by
  ext x
  obtain ⟨c, rfl⟩ := (basis R G α).repr.symm.surjective x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single m a =>
    simp only [Module.Basis.repr_symm_apply, Finsupp.linearCombination_single, basis_apply,
      Algebra.smul_def, map_mul, hr, hz]

section Scalars

variable [Algebra R S] (hr : ∀ a b, algebraMap R S (α a b : R) = (β a b : S))

private def extendLinear : S ⊗[R] twistedMonoidAlgebra R G α ≃ₗ[S] twistedMonoidAlgebra S G β :=
  ((basis R G α).baseChange S).equiv (basis S G β) (Equiv.refl _)

private theorem extendLinear_of (m : G) :
    extendLinear α β (1 ⊗ₜ[R] of m) = of m := by
  rw [← basis_apply, ← Module.Basis.baseChange_apply, extendLinear, Module.Basis.equiv_apply]
  exact basis_apply S G β m

/-- Extension of scalars for a twisted monoid algebra, with no flatness hypothesis. -/
def baseChange (hr : ∀ a b, algebraMap R S (α a b : R) = (β a b : S)) :
    S ⊗[R] twistedMonoidAlgebra R G α ≃ₐ[S] twistedMonoidAlgebra S G β :=
  AlgEquiv.ofLinearEquiv (extendLinear α β) <|
    (LinearMap.map_mul_iff (extendLinear α β).toLinearMap).mpr <|
    LinearMap.ext_basis ((basis R G α).baseChange S) ((basis R G α).baseChange S) fun m n ↦ by
      change extendLinear α β (_ * _) = extendLinear α β _ * extendLinear α β _
      rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, basis_apply,
        basis_apply, extendLinear_of, extendLinear_of, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, of_mul_of, of_mul_of, TensorProduct.tmul_smul, algebra_compatible_smul S,
        map_smul, hr, extendLinear_of]

@[simp] theorem baseChange_tmul_of (s : S) (m : G) :
    baseChange α β hr (s ⊗ₜ[R] of m) = s • of m := by
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
  exact congrArg (s • ·) (extendLinear_of α β m)

@[simp] theorem baseChange_symm_of (m : G) :
    (baseChange α β hr).symm (of m) = 1 ⊗ₜ[R] of m := by
  simp [AlgEquiv.symm_apply_eq]

/-- Extension along the identity agrees with the left unit constraint. -/
@[simp] theorem baseChange_self : baseChange α α (fun _ _ ↦ rfl) =
    Algebra.TensorProduct.lid R _ := by
  apply AlgEquiv.toLinearEquiv_injective
  apply ((basis R G α).baseChange R).ext'
  intro m
  rw [Module.Basis.baseChange_apply, basis_apply]
  simp

/-- Extending twice agrees with direct extension along the scalar tower. -/
theorem baseChange_tower [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (γ : G → G → Tˣ) [IsFactorSet γ]
    (ht : ∀ a b, algebraMap S T (β a b : S) = (γ a b : T)) :
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := T) (A₁ := T))
      (baseChange α β hr)).trans (baseChange β γ ht) =
      (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R S
        (twistedMonoidAlgebra R G α) T).trans
        (baseChange α γ (by intro a b; rw [IsScalarTower.algebraMap_apply R S T, hr, ht])) := by
  apply AlgEquiv.toLinearEquiv_injective
  apply (((basis R G α).baseChange S).baseChange T).ext'
  intro m
  rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, basis_apply]
  simp

end Scalars

variable (φ : R →+* S) (hφ : ∀ a b, φ (α a b : R) = (β a b : S))

/-- The map of twisted algebras induced by a coefficient homomorphism. -/
def mapRingHom : twistedMonoidAlgebra R G α →+* twistedMonoidAlgebra S G β :=
  letI := φ.toAlgebra
  (baseChange α β hφ).toRingEquiv.toRingHom.comp
    Algebra.TensorProduct.includeRight.toRingHom

/-- A coefficient map is the restriction of the scalar extension to the right factor. -/
theorem mapRingHom_apply (x : twistedMonoidAlgebra R G α) :
    letI := φ.toAlgebra
    mapRingHom α β φ hφ x = baseChange α β hφ (1 ⊗ₜ[R] x) := by
  rfl

@[simp] theorem mapRingHom_of (m : G) :
    mapRingHom α β φ hφ (of m) = of m := by
  let _ := φ.toAlgebra
  exact extendLinear_of α β m

@[simp] theorem mapRingHom_smul (a : R) (x : twistedMonoidAlgebra R G α) :
    mapRingHom α β φ hφ (a • x) = φ a • mapRingHom α β φ hφ x := by
  let _ := φ.toAlgebra
  change baseChange α β hφ (1 ⊗ₜ[R] (a • x)) =
    φ a • baseChange α β hφ (1 ⊗ₜ[R] x)
  rw [TensorProduct.tmul_smul, algebra_compatible_smul S, map_smul]
  rfl

@[simp] theorem mapRingHom_algebraMap (a : R) :
    mapRingHom α β φ hφ (algebraMap R (twistedMonoidAlgebra R G α) a) =
      algebraMap S (twistedMonoidAlgebra S G β) (φ a) := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Every coefficient of a finite expansion is transported by the coefficient map. -/
@[simp] theorem repr_mapRingHom (x : twistedMonoidAlgebra R G α) (m : G) :
    (basis S G β).repr (mapRingHom α β φ hφ x) m = φ ((basis R G α).repr x m) := by
  let _ := φ.toAlgebra
  change (basis S G β).repr (extendLinear α β (1 ⊗ₜ[R] x)) m = _
  simp [extendLinear, Module.Basis.equiv, Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
  rfl

/-- A pure tensor is evaluated by mapping coefficients, then scaling. -/
theorem baseChange_tmul [Algebra R S]
    (hr : ∀ a b, algebraMap R S (α a b : R) = (β a b : S))
    (s : S) (x : twistedMonoidAlgebra R G α) :
    baseChange α β hr (s ⊗ₜ[R] x) = s • mapRingHom α β (algebraMap R S) hr x := by
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
  let J := ‹Algebra R S›
  have hi : ∀ (i : Algebra R S), i = J →
      ∀ h : ∀ a b, @algebraMap R S _ _ i (α a b : R) = (β a b : S),
      (letI := J; baseChange α β hr (1 ⊗ₜ[R] x)) =
        (letI := i; baseChange α β h (1 ⊗ₜ[R] x)) := by
    rintro _ rfl _
    rfl
  exact congrArg (s • ·) (hi (algebraMap R S).toAlgebra toAlgebra_algebraMap hr)

@[simp] theorem mapRingHom_id : mapRingHom α α (RingHom.id R) (fun _ _ ↦ rfl) = RingHom.id _ := by
  apply ringHom_ext α <;> simp

/-- Composition transports the factor set along the composite ring map. -/
theorem mapRingHom_comp (γ : G → G → Tˣ) [IsFactorSet γ] (ψ : S →+* T)
    (hψ : ∀ a b, ψ (β a b : S) = (γ a b : T)) :
    (mapRingHom β γ ψ hψ).comp (mapRingHom α β φ hφ) =
      mapRingHom α γ (ψ.comp φ) (fun a b ↦ (congrArg ψ (hφ a b)).trans (hψ a b)) := by
  apply ringHom_ext α <;> simp

end TauCeti.TwistedMonoidAlgebra
