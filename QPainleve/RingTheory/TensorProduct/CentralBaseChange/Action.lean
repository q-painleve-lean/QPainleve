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

variable [Algebra S B] [IsScalarTower R S B] [Module S M] [IsScalarTower R S M]

/-- Restrict both the algebra and the endomorphisms of a representation to the ground ring. -/
def restrictAction (ρ : B →ₐ[S] Module.End S M) : B →ₐ[R] Module.End R M :=
  AlgHom.ofLinearMap ((LinearMap.restrictScalarsₗ R S M M R).comp
    (ρ.restrictScalars R).toLinearMap) (by ext x; simp) (by intros; ext x; simp)

@[simp] theorem restrictAction_apply (ρ : B →ₐ[S] Module.End S M) (b : B) (x : M) :
    restrictAction R S ρ b x = ρ b x := by rfl

end TauCeti.CentralBaseChange
