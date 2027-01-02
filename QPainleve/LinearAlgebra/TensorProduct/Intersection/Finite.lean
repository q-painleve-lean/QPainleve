/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Basic
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.LinearAlgebra.TensorProduct.TensorKer

/-!
# Images of finite intersections after tensoring

A flat cokernel for the diagonal suffices. There is no flatness
hypothesis on the tensor factor or on the individual quotients.
-/

public section

open LinearMap TensorProduct

namespace Submodule

section

variable {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Finite ι]
    (V : Type*) [AddCommMonoid V] [Module R V] {P : ι → Submodule R W}

local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (P i))

/-- If the diagonal has flat cokernel, the image of the tensor of the
intersection is the intersection of the images of the tensors. -/
theorem range_lTensor_iInf_of_flat_cokernel_pi_mkQ
    [Module.Flat R ((∀ i, W ⧸ P i) ⧸ range Δ)] :
    range ((⨅ i, P i).subtype.lTensor V) = ⨅ i, range ((P i).subtype.lTensor V) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  have he := Submodule.exact_subtype_pi_mkQ P
  rw [← (exact_lTensor_of_flat_quotient_range V he).linearMap_ker_eq]
  ext x
  simp only [mem_iInf, ← lTensor_mkQ, mem_ker]
  simpa only [zero_tmul] using lTensor_pi_eq_tmul_iff (fun i ↦ (P i).mkQ) x (0 : V) 0

/-- A common representative for every tuple of classes suffices to
commute the intersection with tensoring as an image. -/
theorem range_lTensor_iInf_of_surjective_pi_mkQ (hs : Function.Surjective Δ) :
    range ((⨅ i, P i).subtype.lTensor V) = ⨅ i, range ((P i).subtype.lTensor V) := by
  have : Module.Flat R ((∀ i, W ⧸ P i) ⧸ range Δ) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  exact range_lTensor_iInf_of_flat_cokernel_pi_mkQ V

end

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S] [Finite ι] (P : ι → Submodule R M)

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

end Submodule
