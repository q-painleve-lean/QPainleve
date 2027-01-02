/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.MonoidAlgebra.Twisted.BaseChange
public import QPainleve.Algebra.MonoidAlgebra.Twisted.WeightAction
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Basic
public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.Action

/-! # Scalar extension of representations across compatible factor sets -/

public noncomputable section

open TensorProduct

namespace TauCeti.TwistedMonoidAlgebra

variable {R S G : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Monoid G]
    {α : G → G → Rˣ} {β : G → G → Sˣ} [IsFactorSet α] [IsFactorSet β]
    (hr : ∀ a b, algebraMap R S (α a b : R) = (β a b : S))
    {M : Type*} [AddCommMonoid M] [Module R M] (ρ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R M)

/-- Extend a representation along a coefficient map preserving the two factor sets. -/
def baseChangeAction : twistedMonoidAlgebra S G β →ₐ[S] Module.End S (S ⊗[R] M) :=
  (CentralBaseChange.baseChangeAction R S ρ).comp (baseChange α β hr).symm.toAlgHom

/-- The extended action is the central extension pulled back along the algebra comparison. -/
theorem baseChangeAction_def :
    baseChangeAction hr ρ =
      (CentralBaseChange.baseChangeAction R S ρ).comp (baseChange α β hr).symm.toAlgHom :=
  (rfl)

/-- Mapping the coefficients of any algebra element extends its action on the module. -/
@[simp] theorem baseChangeAction_mapRingHom (x : twistedMonoidAlgebra R G α) :
    baseChangeAction hr ρ (mapRingHom α β (algebraMap R S) hr x) = (ρ x).baseChange S := by
  have hx := baseChange_tmul α β hr (1 : S) x
  rw [one_smul] at hx
  rw [← hx, baseChangeAction_def, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.symm_apply_apply, CentralBaseChange.baseChangeAction_tmul_eq_smul, one_smul]

/-- The basis monomials act by extending the original operators. -/
@[simp] theorem baseChangeAction_of (m : G) :
    baseChangeAction hr ρ (of m) = (ρ (of m)).baseChange S := by
  simp only [baseChangeAction_def, AlgEquiv.toAlgHom_apply, AlgHom.comp_apply,
    TwistedMonoidAlgebra.baseChange_symm_of, CentralBaseChange.baseChangeAction_tmul_eq_smul,
    one_smul]

/-- After identifying the extended line with the new coefficient ring,
the entire bilinear weight action agrees with extension of scalars. -/
@[simp] theorem weightAction_baseChange (m : G) (z : S ⊗[R] R) :
    weightAction (baseChangeAction hr ρ) m (AlgebraTensorModule.rid R S S z) =
      (weightAction ρ m).baseChange₂ S z := by
  obtain ⟨s, rfl⟩ := (AlgebraTensorModule.rid R S S).symm.surjective z
  rw [LinearEquiv.apply_symm_apply, AlgebraTensorModule.rid_symm_apply, LinearMap.baseChange₂_tmul,
    weightAction_one, weightAction_eq_smul, baseChangeAction_of]

/-- Extending an intertwiner gives an intertwiner for the entire extended algebra. -/
theorem intertwines_baseChangeAction {M' : Type*} [AddCommMonoid M'] [Module R M']
    (σ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R M') (e : M →ₗ[R] M')
    (h : ∀ a, Function.Semiconj e (ρ a) (σ a)) :
    ∀ z, Function.Semiconj (e.baseChange S) (baseChangeAction hr ρ z)
      (baseChangeAction hr σ z) := by
  intro z
  simp only [baseChangeAction_def, AlgHom.comp_apply]
  exact CentralBaseChange.intertwines_baseChangeAction R S ρ σ e h _

/-- Testing the extended action suffices whenever scalar extension
is injective on the relevant Hom space. -/
theorem intertwines_baseChangeAction_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (σ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R M')
    (hi : Function.Injective (LinearMap.baseChange S :
      (M →ₗ[R] M') → S ⊗[R] M →ₗ[S] S ⊗[R] M')) {e : M →ₗ[R] M'} :
    (∀ z, Function.Semiconj (e.baseChange S) (baseChangeAction hr ρ z)
      (baseChangeAction hr σ z)) ↔ ∀ a, Function.Semiconj e (ρ a) (σ a) := by
  rw [← CentralBaseChange.intertwines_baseChangeAction_iff R S ρ σ hi]
  simp only [baseChangeAction_def, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  exact ((baseChange α β hr).symm.surjective.forall (p := fun z ↦
    Function.Semiconj (e.baseChange S) (CentralBaseChange.baseChangeAction R S ρ z)
      (CentralBaseChange.baseChangeAction R S σ z))).symm

end TauCeti.TwistedMonoidAlgebra
