/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Pi
public import QPainleve.LinearAlgebra.TensorProduct.Submodule
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Scalar extension of a finite diagonal of quotients

The cokernel of a diagonal extends without a flatness hypothesis.
Surjectivity therefore persists, and for a surjective diagonal, extension
of the intersection as an image gives the recomputed intersection.
-/

public noncomputable section

open TensorProduct LinearMap

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Ring S] [Algebra R S]

variable [Finite ι] (P : ι → Submodule R M)

local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "ΔS" => (LinearMap.pi fun i ↦ mkQ (Submodule.baseChange S (P i)))

/-- Extension distributes over the finite product of local quotients. -/
def piQuotientBaseChange :
    S ⊗[R] (∀ i, M ⧸ P i) ≃ₗ[S] ∀ i, (S ⊗[R] M) ⧸ (P i).baseChange S :=
  (piRightBaseChange R S (fun i ↦ M ⧸ P i)).trans
    (LinearEquiv.piCongrRight fun i ↦ baseChangeQuotientEquiv S (P i))

@[simp] theorem piQuotientBaseChange_tmul (s : S) (x : ∀ i, M ⧸ P i) (i : ι) :
    piQuotientBaseChange S P (s ⊗ₜ[R] x) i =
      baseChangeQuotientEquiv S (P i) (s ⊗ₜ[R] x i) := by
  simp [piQuotientBaseChange]

/-- Under this identification the extended map is the new diagonal. -/
theorem piQuotientBaseChange_comp :
    (piQuotientBaseChange S P).toLinearMap ∘ₗ (Δ).baseChange S = ΔS := by
  ext x i
  simp

/-- Surjectivity persists for arbitrary extensions. -/
theorem surjective_pi_mkQ_baseChange (hs : Function.Surjective Δ) :
    Function.Surjective ΔS := by
  rw [← piQuotientBaseChange_comp]
  exact (piQuotientBaseChange S P).surjective.comp (baseChange_surjective S hs)

/-- The diagonal intersection commutes with base change when its cokernel is flat. -/
theorem baseChange_iInf_of_flat_cokernel_pi_mkQ [Module.Flat R ((∀ i, M ⧸ P i) ⧸ range Δ)] :
    (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S := by
  have he := congrArg ker (piQuotientBaseChange_comp S P)
  rw [ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _), ker_baseChange_of_flat_quotient_range S Δ] at he
  simpa only [ker_pi, ker_mkQ] using he

/-- For a surjective diagonal, extension of the intersection as an image
commutes with recomputing the intersection. -/
theorem baseChange_iInf_of_surjective_pi_mkQ (hs : Function.Surjective Δ) :
    (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S := by
  have : Module.Flat R ((∀ i, M ⧸ P i) ⧸ LinearMap.range Δ) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  exact baseChange_iInf_of_flat_cokernel_pi_mkQ S P

/-- Fix the tensor base for quotients of the product of extended quotients. -/
local instance extendedGroup : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup

/-- The diagonal cokernel can always be recomputed after extension. -/
def piMkQCokernelBaseChange :
    S ⊗[R] ((∀ i, M ⧸ P i) ⧸ LinearMap.range Δ) ≃ₗ[S]
      (∀ i, (S ⊗[R] M) ⧸ (P i).baseChange S) ⧸ LinearMap.range ΔS :=
  (cokernelBaseChangeEquivOfRange S Δ _ rfl).trans
    (Quotient.equiv _ _ (piQuotientBaseChange S P) (by
      rw [← range_comp, piQuotientBaseChange_comp]))

@[simp] theorem piMkQCokernelBaseChange_tmul_mk (s : S) (x : ∀ i, M ⧸ P i) :
    piMkQCokernelBaseChange S P (s ⊗ₜ[R] Quotient.mk x) =
      (LinearMap.range ΔS).mkQ (piQuotientBaseChange S P (s ⊗ₜ[R] x)) := by
  simp [piMkQCokernelBaseChange]

/-- The diagonal comparison intertwines the extended and recomputed cokernel projections. -/
theorem piMkQCokernelBaseChange_comp_mkQ :
    (piMkQCokernelBaseChange S P).toLinearMap ∘ₗ (LinearMap.range Δ).mkQ.baseChange S =
      (LinearMap.range ΔS).mkQ ∘ₗ (piQuotientBaseChange S P).toLinearMap := by
  ext x
  simp

variable {P}

local notation "L" => (⨅ i, P i)

omit [Finite ι] in
/-- The tensor of an embedded intersection is the recomputed intersection
whenever the two image submodules agree. -/
def iInfEquivOfEq (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S)) :
    S ⊗[R] ↥L ≃ₗ[S] ↥(⨅ i, (P i).baseChange S) :=
  ((L).baseChangeEquivOfInjective hi).trans (LinearEquiv.ofEq _ _ he)

omit [Finite ι] in
@[simp] theorem iInfEquivOfEq_tmul (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S)) (s : S) (x : ↥L) :
    (iInfEquivOfEq S he hi (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] x.val := by
  simp [iInfEquivOfEq]

end Submodule
