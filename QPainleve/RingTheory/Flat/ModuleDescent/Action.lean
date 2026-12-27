/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.ModuleDescent.Canonical
public import TauCeti.RingTheory.Flat.EffectiveDescent
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic

/-!
# Descent of algebra actions

The coactions on an algebra and a left module are compatible when the module
coaction intertwines the action with its scalar extension along the algebra
coaction. This condition makes the descended vectors stable under the descended
algebra. The two comparison isomorphisms recover the original action.
-/

public noncomputable section

open Module TensorProduct

namespace QPainleve.ModuleDescent

section Scalars

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    {B M : Type*} [Semiring B] [Algebra R B] [AddCommMonoid M] [Module R M]

/-- Extend an action to the scalar extensions of both the algebra and the module. -/
def baseChangeAction (ρ : B →ₐ[R] Module.End R M) :
    S ⊗[R] B →ₐ[S] Module.End S (S ⊗[R] M) :=
  letI := Module.compHom M ρ.toRingHom
  letI := ρ.isScalarTower_compHom (M := M)
  TauCeti.CentralBaseChange.lsmul R S B M

/-- The action of a pure algebra tensor on the entire scalar extension. -/
theorem baseChangeAction_tmul_eq_smul (ρ : B →ₐ[R] Module.End R M) (s : S) (b : B) :
    baseChangeAction R S ρ (s ⊗ₜ[R] b) = s • (ρ b).baseChange S := by
  let := Module.compHom M ρ.toRingHom
  let := ρ.isScalarTower_compHom (M := M)
  exact TauCeti.CentralBaseChange.lsmul_tmul (M := M) s b

@[simp] theorem baseChangeAction_tmul (ρ : B →ₐ[R] Module.End R M)
    (s : S) (b : B) (t : S) (x : M) :
    baseChangeAction R S ρ (s ⊗ₜ[R] b) (t ⊗ₜ[R] x) = (s * t) ⊗ₜ[R] ρ b x := by
  let := Module.compHom M ρ.toRingHom
  let := ρ.isScalarTower_compHom (M := M)
  exact TauCeti.CentralBaseChange.tmul_smul_tmul s t b x

variable [Algebra S B] [IsScalarTower R S B] [Module S M] [IsScalarTower R S M]

/-- Restrict both the algebra and the endomorphisms of a representation to the ground ring. -/
def restrictAction (ρ : B →ₐ[S] Module.End S M) : B →ₐ[R] Module.End R M :=
  AlgHom.ofLinearMap ((LinearMap.restrictScalarsₗ R S M M R).comp
    (ρ.restrictScalars R).toLinearMap) (by ext x; simp) (by intros; ext x; simp)

@[simp] theorem restrictAction_apply (ρ : B →ₐ[S] Module.End S M) (b : B) (x : M) :
    restrictAction R S ρ b x = ρ b x := by rfl

end Scalars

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
    (fun b x hx ↦ h.mem_descended b ⟨x, hx⟩)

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
