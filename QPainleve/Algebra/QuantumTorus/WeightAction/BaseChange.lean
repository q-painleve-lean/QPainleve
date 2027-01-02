/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.WeightAction.Basic
public import QPainleve.Algebra.MonoidAlgebra.Twisted.ActionBaseChange

/-! # Scalar extension of representations of the oriented quantum torus -/

public noncomputable section

open Module TauCeti Multiplicative TensorProduct
open TwistedMonoidAlgebra (of)

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

namespace QPainleve.IntegralTorus

variable {R : Type*} [CommSemiring R] {q : Rˣ}
    {M : Type*} [AddCommMonoid M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M)

variable (S : Type*) [CommSemiring S] [Algebra R S]

local notation "qS" => Units.map (algebraMap R S : R →* S) q

/-- Scalar extension on representations uses the canonical comparison of
twisted algebras and central scalar extension of the original action. -/
def baseChangeAction : OrientedTorus o hN qS →ₐ[S] Module.End S (S ⊗[R] M) :=
  TwistedMonoidAlgebra.baseChangeAction (β := orientedFactor o hN qS)
    (fun a b ↦ by
      rw [orientedFactor_apply, orientedFactor_apply, ← map_zpow]
      rfl) ρ

/-- The extended oriented action uses the coefficient comparison of its factor sets. -/
theorem baseChangeAction_def :
    baseChangeAction ρ S =
      TwistedMonoidAlgebra.baseChangeAction (β := orientedFactor o hN qS)
        (fun a b ↦ by
          rw [orientedFactor_apply, orientedFactor_apply, ← map_zpow]
          rfl) ρ :=
  (rfl)

/-- Transporting a torus element along the coefficient map extends its operator. -/
@[simp] theorem baseChangeAction_mapRingHom (x : OrientedTorus o hN q) :
    baseChangeAction ρ S (TwistedMonoidAlgebra.mapRingHom (orientedFactor o hN q)
      (orientedFactor o hN qS) (algebraMap R S) (fun a b ↦ by
        rw [orientedFactor_apply, orientedFactor_apply, ← map_zpow]
        rfl) x) = (ρ x).baseChange S := by
  rw [baseChangeAction_def]
  exact TwistedMonoidAlgebra.baseChangeAction_mapRingHom _ _ _

/-- The basis monomials act by extending the original operators. -/
@[simp] theorem baseChangeAction_of (m : Multiplicative (Dual ℤ N)) :
    baseChangeAction ρ S (of m) = (ρ (of m)).baseChange S := by
  rw [baseChangeAction_def]
  exact TwistedMonoidAlgebra.baseChangeAction_of _ _ _

/-- After identifying the extended line with the new coefficient ring,
the entire bilinear weight action agrees with extension of scalars. -/
@[simp] theorem weightAction_baseChange (m : Dual ℤ N) (z : S ⊗[R] R) :
    weightAction (baseChangeAction ρ S) m (AlgebraTensorModule.rid R S S z) =
      (weightAction ρ m).baseChange₂ S z := by
  rw [weightAction_def, weightAction_def, baseChangeAction_def]
  exact TwistedMonoidAlgebra.weightAction_baseChange _ _ _ _

/-- Extending an intertwiner gives an intertwiner for the entire new torus. -/
theorem intertwines_baseChangeAction {M' : Type*} [AddCommMonoid M'] [Module R M']
    (σ : OrientedTorus o hN q →ₐ[R] Module.End R M') (e : M →ₗ[R] M')
    (h : ∀ a, Function.Semiconj e (ρ a) (σ a)) :
    ∀ z, Function.Semiconj (e.baseChange S) (baseChangeAction ρ S z) (baseChangeAction σ S z) := by
  rw [baseChangeAction_def, baseChangeAction_def]
  exact TwistedMonoidAlgebra.intertwines_baseChangeAction _ _ _ _ h

variable {W V : Type*} [AddCommMonoid W] [Module R W] [AddCommMonoid V] [Module R V]
    {α : OrientedTorus o hN q →ₐ[R] Module.End R W}
    {β : OrientedTorus o hN q →ₐ[R] Module.End R V}

/-- Testing the extended action suffices whenever scalar extension
is injective on the relevant Hom space. -/
theorem intertwines_baseChangeAction_iff
    (hi : Function.Injective (LinearMap.baseChange S :
      (W →ₗ[R] V) → S ⊗[R] W →ₗ[S] S ⊗[R] V)) {f : W →ₗ[R] V} :
    (∀ z, Function.Semiconj (f.baseChange S) (baseChangeAction α S z) (baseChangeAction β S z)) ↔
      ∀ a, Function.Semiconj f (α a) (β a) := by
  refine ⟨fun H a ↦ ?_, intertwines_baseChangeAction α S β f⟩
  have he : f ∘ₗ α a = (β a) ∘ₗ f := by
    apply hi
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, ← baseChangeAction_mapRingHom,
      ← baseChangeAction_mapRingHom β]
    exact LinearMap.ext (H _)
  exact fun x ↦ LinearMap.congr_fun he x

end QPainleve.IntegralTorus
