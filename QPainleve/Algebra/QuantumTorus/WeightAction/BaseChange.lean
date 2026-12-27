/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.WeightAction.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
import QPainleve.Algebra.MonoidAlgebra.Twisted.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-! # Scalar extension of representations of the oriented quantum torus -/

public noncomputable section

open Module TauCeti TwistedMonoidAlgebra Multiplicative TensorProduct

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

namespace QPainleve.IntegralTorus

variable {R : Type*} [CommSemiring R] {q : Rˣ}
    {M : Type*} [AddCommMonoid M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M)

variable (S : Type*) [CommSemiring S] [Algebra R S]

local notation "qS" => Units.map (RingHom.toMonoidHom (algebraMap R S)) q

/-- Scalar extension on representations uses the canonical comparison of
twisted algebras and the tensor product of endomorphisms. -/
def baseChangeAction : OrientedTorus o hN qS →ₐ[S] Module.End S (S ⊗[R] M) :=
  ((LinearMap.tensorProductEnd R S M).comp (Algebra.TensorProduct.map (AlgHom.id S S) ρ)).comp
    (TwistedMonoidAlgebra.baseChange (orientedFactor o hN q) (orientedFactor o hN qS)
      (fun a b ↦ by
        rw [orientedFactor_apply, orientedFactor_apply, ← map_zpow]
        rfl)).symm.toAlgHom

/-- The basis monomials act by extending the original operators. -/
@[simp] theorem baseChangeAction_of (m : Multiplicative (Dual ℤ N)) :
    baseChangeAction ρ S (of m) = (ρ (of m)).baseChange S := by
  simp only [baseChangeAction, AlgEquiv.toAlgHom_apply, AlgHom.comp_apply,
    TwistedMonoidAlgebra.baseChange_symm_of, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    LinearMap.tensorProductEnd_tmul, one_smul]

/-- After identifying the extended line with the new coefficient ring,
the entire bilinear weight action agrees with extension of scalars. -/
theorem weightAction_baseChange (m : Dual ℤ N) (z : S ⊗[R] R) :
    weightAction (baseChangeAction ρ S) m (AlgebraTensorModule.rid R S S z) =
      (weightAction ρ m).baseChange₂ S z := by
  obtain ⟨s, rfl⟩ := (AlgebraTensorModule.rid R S S).symm.surjective z
  rw [LinearEquiv.apply_symm_apply, AlgebraTensorModule.rid_symm_apply, LinearMap.baseChange₂_tmul,
    weightAction_one, weightAction_eq_smul, baseChangeAction_of]

/-- Extending an intertwiner gives an intertwiner for the entire new torus. -/
theorem intertwines_baseChangeAction {M' : Type*} [AddCommMonoid M'] [Module R M']
    (σ : OrientedTorus o hN q →ₐ[R] Module.End R M') (e : M →ₗ[R] M')
    (h : ∀ a, Function.Semiconj e (ρ a) (σ a)) :
    ∀ z, Function.Semiconj (e.baseChange S) (baseChangeAction ρ S z) (baseChangeAction σ S z) := by
  apply (intertwines_iff_weightAction _ _ _).mpr
  intro m b
  rw [weightAction_eq_smul, weightAction_eq_smul, baseChangeAction_of, baseChangeAction_of]
  let z := of (ofAdd m) (α := orientedFactor o hN q)
  have hz : e ∘ₗ ρ z = σ z ∘ₗ e := LinearMap.ext (h z)
  have hS := congrArg (LinearMap.baseChange S) hz
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hS
  intro x
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  exact congrArg (b • ·) (DFunLike.congr_fun hS x)

end QPainleve.IntegralTorus
