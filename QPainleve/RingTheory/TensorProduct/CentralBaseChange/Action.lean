/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Extension and restriction of representations

For central scalar extension, extend the acting algebra and its module at once.
Restriction changes the scalar ring of the algebra and the endomorphisms together.
-/

public noncomputable section

open Module TensorProduct

namespace TauCeti.CentralBaseChange

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    {B M : Type*} [Semiring B] [Algebra R B] [AddCommMonoid M] [Module R M]

/-- Extend an action to the scalar extensions of both the algebra and the module. -/
def baseChangeAction (ρ : B →ₐ[R] Module.End R M) :
    S ⊗[R] B →ₐ[S] Module.End S (S ⊗[R] M) :=
  letI := Module.compHom M ρ.toRingHom
  letI := ρ.isScalarTower_compHom (M := M)
  lsmul R S B M

/-- The action of a pure algebra tensor on the entire scalar extension. -/
theorem baseChangeAction_tmul_eq_smul (ρ : B →ₐ[R] Module.End R M) (s : S) (b : B) :
    baseChangeAction R S ρ (s ⊗ₜ[R] b) = s • (ρ b).baseChange S := by
  let := Module.compHom M ρ.toRingHom
  let := ρ.isScalarTower_compHom (M := M)
  exact lsmul_tmul (M := M) s b

@[simp] theorem baseChangeAction_tmul (ρ : B →ₐ[R] Module.End R M)
    (s : S) (b : B) (t : S) (x : M) :
    baseChangeAction R S ρ (s ⊗ₜ[R] b) (t ⊗ₜ[R] x) = (s * t) ⊗ₜ[R] ρ b x := by
  let := Module.compHom M ρ.toRingHom
  let := ρ.isScalarTower_compHom (M := M)
  exact tmul_smul_tmul s t b x

section

variable {R}

/-- Extending an action restricted along an algebra homomorphism
agrees with restricting the extended action. -/
theorem baseChangeAction_comp {A : Type*} [Semiring A] [Algebra R A]
    (ρ : B →ₐ[R] Module.End R M) (σ : A →ₐ[R] B) :
    baseChangeAction R S (ρ.comp σ) = (baseChangeAction R S ρ).comp
      (Algebra.TensorProduct.map (AlgHom.id S S) σ) := by
  refine Algebra.TensorProduct.ext' fun s a ↦ AlgebraTensorModule.ext fun t n ↦ ?_
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    baseChangeAction_tmul]

/-- The extension of the representation of an algebra on a module
is the central action on the extended module. -/
@[simp] theorem baseChangeAction_lsmul [Module B M] [IsScalarTower R B M] :
    baseChangeAction R S (Algebra.lsmul R R M (A := B)) = lsmul R S B M := by
  refine Algebra.TensorProduct.ext' fun s a ↦ ?_
  rw [baseChangeAction_tmul_eq_smul, lsmul_tmul]

end

/-- An intertwiner of two representations extends to the entire scalar-extended algebra. -/
theorem intertwines_baseChangeAction {M' : Type*} [AddCommMonoid M'] [Module R M']
    (ρ : B →ₐ[R] Module.End R M) (σ : B →ₐ[R] Module.End R M') (e : M →ₗ[R] M')
    (h : ∀ b, Function.Semiconj e (ρ b) (σ b)) :
    ∀ z, Function.Semiconj (e.baseChange S) (baseChangeAction R S ρ z)
      (baseChangeAction R S σ z) := by
  have he : (baseChangeAction R S ρ).toLinearMap.compr₂ (e.baseChange S) =
      (baseChangeAction R S σ).toLinearMap.compl₂ (e.baseChange S) := by
    refine LinearMap.ext_one_tmul₂ fun b y ↦ ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, AlgHom.toLinearMap_apply,
      baseChangeAction_tmul, LinearMap.baseChange_tmul, h b y]
  exact fun z x ↦ DFunLike.congr_fun (DFunLike.congr_fun he z) x

/-- Testing the extended action suffices whenever scalar extension
is injective on the relevant Hom space. -/
theorem intertwines_baseChangeAction_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (ρ : B →ₐ[R] Module.End R M) (σ : B →ₐ[R] Module.End R M')
    (hi : Function.Injective (LinearMap.baseChange S :
      (M →ₗ[R] M') → S ⊗[R] M →ₗ[S] S ⊗[R] M')) {e : M →ₗ[R] M'} :
    (∀ z, Function.Semiconj (e.baseChange S) (baseChangeAction R S ρ z)
      (baseChangeAction R S σ z)) ↔ ∀ b, Function.Semiconj e (ρ b) (σ b) := by
  refine ⟨fun H b ↦ ?_, intertwines_baseChangeAction R S ρ σ e⟩
  have he : e ∘ₗ ρ b = (σ b) ∘ₗ e := by
    apply hi
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    have hz := H (1 ⊗ₜ[R] b)
    rw [baseChangeAction_tmul_eq_smul, baseChangeAction_tmul_eq_smul, one_smul, one_smul] at hz
    exact LinearMap.ext hz
  exact fun x ↦ LinearMap.congr_fun he x

variable [Algebra S B] [IsScalarTower R S B] [Module S M] [IsScalarTower R S M]

/-- Restrict both the algebra and the endomorphisms of a representation to the ground ring. -/
def restrictAction (ρ : B →ₐ[S] Module.End S M) : B →ₐ[R] Module.End R M :=
  AlgHom.ofLinearMap ((LinearMap.restrictScalarsₗ R S M M R).comp
    (ρ.restrictScalars R).toLinearMap) (by ext x; simp) (by intros; ext x; simp)

@[simp] theorem restrictAction_apply (ρ : B →ₐ[S] Module.End S M) (b : B) (x : M) :
    restrictAction R S ρ b x = ρ b x := by rfl

end TauCeti.CentralBaseChange
