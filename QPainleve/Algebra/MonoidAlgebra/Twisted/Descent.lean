/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.MonoidAlgebra.Twisted.ActionBaseChange
public import QPainleve.RingTheory.Flat.ModuleDescent.Hom
import QPainleve.Algebra.MonoidAlgebra.Twisted.Intertwiner

/-! # Descent of twisted monoid actions from homogeneous operators

Only the basis operators must preserve the descent datum. An arbitrary
operator with coefficients in the larger ring need not descend.
-/

public noncomputable section

open QPainleve TensorProduct

namespace TauCeti.TwistedMonoidAlgebra

variable {R S G M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Monoid G]
    {α : G → G → Rˣ} {β : G → G → Sˣ} [IsFactorSet α] [IsFactorSet β]
    [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    (hr : ∀ a b, algebraMap R S (α a b : R) = (β a b : S))
    (D : ModuleDescent R S M) (ρ : twistedMonoidAlgebra S G β →ₐ[S] Module.End S M)
    (hρ : ∀ g, D.CompatibleHom D (ρ (of g)))

/-- The descended basis operators have the factor set over the base ring. -/
def descendedAction : twistedMonoidAlgebra R G α →ₐ[R] Module.End R D.descended :=
  lift (fun g ↦ (hρ g).descend) (by
    ext x
    rw [ModuleDescent.CompatibleHom.coe_descend, of_one, map_one]
    rfl) (by
    intro g h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [mul_apply_eq_comp, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
      ModuleDescent.CompatibleHom.coe_descend, ModuleDescent.CompatibleHom.coe_descend,
      ModuleDescent.CompatibleHom.coe_descend, ← mul_apply_eq_comp, ← map_mul, of_mul_of,
      map_smul, LinearMap.smul_apply, ← hr, algebraMap_smul])

@[simp] theorem descendedAction_of (g : G) :
    descendedAction hr D ρ hρ (of g) = (hρ g).descend :=
  lift_of _ _ _ _

section

variable {R S G M : Type*} [CommRing R] [CommRing S] [Algebra R S] [Monoid G]
    {α : G → G → Rˣ} {β : G → G → Sˣ} [IsFactorSet α] [IsFactorSet β]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (hr : ∀ a b, algebraMap R S (α a b : R) = (β a b : S))
    (D : ModuleDescent R S M) (ρ : twistedMonoidAlgebra S G β →ₐ[S] Module.End S M)
    (hρ : ∀ g, D.CompatibleHom D (ρ (of g))) [Module.Flat R S]

/-- Extending the descended representation recovers the action of
the entire twisted algebra through the descent comparison. -/
theorem semiconj_baseChangeEquiv_descendedAction (z : twistedMonoidAlgebra S G β) :
    Function.Semiconj D.baseChangeEquiv
      (baseChangeAction hr (descendedAction hr D ρ hρ) z) (ρ z) := by
  refine (semiconj_iff_of _ _ D.baseChangeEquiv.toLinearMap).mpr (fun g ↦ ?_) z
  rw [baseChangeAction_of, descendedAction_of]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, D.baseChangeEquiv_tmul,
      D.baseChangeEquiv_tmul, ModuleDescent.CompatibleHom.coe_descend, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end

end TauCeti.TwistedMonoidAlgebra
