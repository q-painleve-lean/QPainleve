/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.ModuleDescent.Canonical.Basic
public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.Action
public import TauCeti.RingTheory.Flat.EffectiveDescent
import TauCeti.LinearAlgebra.End.Restrict

/-!
# Descent of algebra actions

The coactions on an algebra and a left module are compatible when the module
coaction intertwines the action with its scalar extension along the algebra
coaction. This condition makes the descended vectors stable under the descended
algebra. The two comparison isomorphisms recover the original action.
-/

public noncomputable section

open Module TensorProduct TauCeti.CentralBaseChange

namespace QPainleve.ModuleDescent

section Semiring

variable {R S M B : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Semiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (A : TauCeti.Algebra.DescentDatum R S B) (D : ModuleDescent R S M)
    (ρ : B →ₐ[S] Module.End S M)

/-- The module coaction intertwines the action with the extended action pulled
back along the algebra coaction. The algebra may be noncommutative. -/
def Compatible : Prop :=
  ∀ b x, D.coaction (ρ b x) =
    baseChangeAction R S (restrictAction R S ρ) (A.coaction b) (D.coaction x)

theorem compatible_iff : Compatible A D ρ ↔ ∀ b x, D.coaction (ρ b x) =
    baseChangeAction R S (restrictAction R S ρ) (A.coaction b) (D.coaction x) := Iff.rfl

variable (h : Compatible A D ρ)

/-- A descended operator carries descended vectors into the descended submodule. -/
theorem Compatible.mem_descended {A : TauCeti.Algebra.DescentDatum R S B}
    {D : ModuleDescent R S M} {ρ : B →ₐ[S] Module.End S M} (h : Compatible A D ρ)
    (b : A.descended) (x : D.descended) : ρ b x ∈ D.descended := by
  rw [D.mem_descended_iff, h, A.mem_descended_iff.mp b.property, D.coaction_coe_descended x,
    baseChangeAction_tmul, one_mul, restrictAction_apply]

/-- Restrict a compatible representation to the descended algebra and module. -/
def descendedAction : A.descended →ₐ[R] Module.End R D.descended :=
  ((restrictAction R S ρ).comp A.descended.val).restrictEnd D.descended
    (fun b x hx ↦ by
      rw [AlgHom.comp_apply, restrictAction_apply]
      exact h.mem_descended b ⟨x, hx⟩)

@[simp] theorem coe_descendedAction_apply (b : A.descended) (x : D.descended) :
    (descendedAction A D ρ h b x : M) = ρ b x := by
  exact (AlgHom.coe_restrictEnd_apply _ _ _ b x).trans (restrictAction_apply R S ρ b x)

end Semiring

variable {R S M B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (A : TauCeti.Algebra.DescentDatum R S B) (D : ModuleDescent R S M)
    (ρ : B →ₐ[S] Module.End S M) (h : Compatible A D ρ)

variable [Module.Flat R S]

/-- After extension of scalars the comparison isomorphisms intertwine the
descended representation and the original one. -/
theorem baseChangeEquiv_descendedAction (b : S ⊗[R] A.descended) (x : S ⊗[R] D.descended) :
    D.baseChangeEquiv (baseChangeAction R S (descendedAction A D ρ h) b x) =
      ρ (A.baseChangeEquiv b) (D.baseChangeEquiv x) := by
  induction b using TensorProduct.inductionOn with
  | add b c hb hc => simp [hb, hc]
  | tmul s b =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t x =>
      simp [TauCeti.Algebra.DescentDatum.baseChangeEquiv_tmul, mul_smul, smul_comm s t]

/-- A representation extended from the ground ring respects the two canonical coactions. -/
theorem compatible_baseChangeAction (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    {B M : Type*} [Semiring B] [Algebra R B] [AddCommMonoid M] [Module R M]
    (ρ : B →ₐ[R] Module.End R M) :
    Compatible (TauCeti.Algebra.DescentDatum.baseChange R S B) (baseChange R S M)
      (baseChangeAction R S ρ) := by
  intro b x
  induction b using TensorProduct.inductionOn with
  | add b c hb hc => simp [hb, hc]
  | tmul s b =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t x => simp

end QPainleve.ModuleDescent
