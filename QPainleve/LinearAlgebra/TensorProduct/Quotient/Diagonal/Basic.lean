/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Pi
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
import QPainleve.LinearAlgebra.TensorProduct.Basic
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite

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

section

variable (S : Type*) [Semiring S] [Algebra R S] [Finite ι] (P : ι → Submodule R M)

local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (P i))

/-- The diagonal intersection commutes with base change when its cokernel is flat. -/
theorem baseChange_iInf_of_flat_cokernel_pi_mkQ [Module.Flat R ((∀ i, M ⧸ P i) ⧸ range Δ)] :
    (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S :=
  baseChange_eq_iInf_of_range_lTensor_eq_iInf
    (range_lTensor_iInf_of_flat_cokernel_pi_mkQ S)

/-- For a surjective diagonal, extension of the intersection as an image
commutes with recomputing the intersection. -/
theorem baseChange_iInf_of_surjective_pi_mkQ (hs : Function.Surjective Δ) :
    (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S :=
  baseChange_eq_iInf_of_range_lTensor_eq_iInf
    (range_lTensor_iInf_of_surjective_pi_mkQ S hs)

end

variable (S : Type*) [Ring S] [Algebra R S]

section

variable [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (P : ∀ i, Submodule R (V i))

/-- Extension distributes over the finite product of local quotients. -/
def piQuotientBaseChange :
    S ⊗[R] (∀ i, V i ⧸ P i) ≃ₗ[S] ∀ i, (S ⊗[R] V i) ⧸ (P i).baseChange S :=
  (piRightBaseChange R S (fun i ↦ V i ⧸ P i)).trans
    (LinearEquiv.piCongrRight fun i ↦ quotientBaseChangeEquiv S (P i))

@[simp] theorem piQuotientBaseChange_tmul (s : S) (x : ∀ i, V i ⧸ P i) (i : ι) :
    piQuotientBaseChange S P (s ⊗ₜ[R] x) i =
      quotientBaseChangeEquiv S (P i) (s ⊗ₜ[R] x i) := by
  simp [piQuotientBaseChange]

/-- Extension also intertwines reduction along a family of different
maps out of one source, with varying targets and denominators. -/
theorem piQuotientBaseChange_comp_pi_mkQ_comp (g : ∀ i, M →ₗ[R] V i) :
    (piQuotientBaseChange S P).toLinearMap ∘ₗ
      (LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ g i).baseChange S =
        LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ ∘ₗ (g i).baseChange S := by
  ext x i
  simp

/-- A family of quotient tests which is jointly surjective stays so
after any change of coefficients. -/
theorem surjective_pi_mkQ_comp_baseChange {g : ∀ i, M →ₗ[R] V i}
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ g i)) :
    Function.Surjective
      (LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ ∘ₗ (g i).baseChange S) := by
  rw [← piQuotientBaseChange_comp_pi_mkQ_comp]
  exact (piQuotientBaseChange S P).surjective.comp (baseChange_surjective S hs)

/-- The kernel of a family of quotient tests commutes with scalar extension
when the combined map has flat cokernel. -/
theorem ker_pi_mkQ_comp_baseChange_of_flat_cokernel (g : ∀ i, M →ₗ[R] V i)
    [Module.Flat R ((∀ i, V i ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ g i))] :
    ker (LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ ∘ₗ (g i).baseChange S) =
      (ker (LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ g i)).baseChange S := by
  rw [← piQuotientBaseChange_comp_pi_mkQ_comp,
    ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _), ker_baseChange_of_flat_quotient_range S]

/-- For jointly surjective quotient tests, extending their common kernel
gives the kernel of the recomputed tests over any coefficient algebra. -/
theorem ker_pi_mkQ_comp_baseChange {g : ∀ i, M →ₗ[R] V i}
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ g i)) :
    ker (LinearMap.pi fun i ↦ ((P i).baseChange S).mkQ ∘ₗ (g i).baseChange S) =
      (ker (LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ g i)).baseChange S := by
  have : Module.Flat R ((∀ i, V i ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ g i)) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  exact ker_pi_mkQ_comp_baseChange_of_flat_cokernel S P g

end

variable [Finite ι] (P : ι → Submodule R M)

local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "ΔS" => (LinearMap.pi fun i ↦ mkQ (Submodule.baseChange S (P i)))

/-- Under this identification the extended map is the new diagonal. -/
theorem piQuotientBaseChange_comp :
    (piQuotientBaseChange S P).toLinearMap ∘ₗ (Δ).baseChange S = ΔS := by
  simpa using piQuotientBaseChange_comp_pi_mkQ_comp S P (fun _ ↦ LinearMap.id)

/-- Surjectivity persists for arbitrary extensions. -/
theorem surjective_pi_mkQ_baseChange (hs : Function.Surjective Δ) :
    Function.Surjective ΔS := by
  simpa using surjective_pi_mkQ_comp_baseChange S P (g := fun _ ↦ LinearMap.id) hs

/-- Fix the tensor base for quotients of the product of extended quotients. -/
local instance extendedGroup : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup

/-- The diagonal cokernel can always be recomputed after extension. -/
def piMkQCokernelBaseChange :
    S ⊗[R] ((∀ i, M ⧸ P i) ⧸ LinearMap.range Δ) ≃ₗ[S]
      (∀ i, (S ⊗[R] M) ⧸ (P i).baseChange S) ⧸ LinearMap.range ΔS :=
  ((quotientBaseChangeEquiv S (LinearMap.range Δ)).trans
    (quotEquivOfEq _ _ (LinearMap.range_baseChange Δ).symm)).trans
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

end Submodule
