/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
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

/-- An intersection formula for tensor images over the original ring
also computes the intersection of the extended submodules. -/
theorem baseChange_eq_iInf_of_range_lTensor_eq_iInf {ι : Sort*} {R W S : Type*}
    [CommSemiring R] [AddCommMonoid W] [Module R W] [Semiring S] [Algebra R S]
    {Q : Submodule R W} {P : ι → Submodule R W}
    (h : range (Q.subtype.lTensor S) = ⨅ i, range ((P i).subtype.lTensor S)) :
    Q.baseChange S = ⨅ i, (P i).baseChange S := by
  ext x
  simpa only [Submodule.baseChange, mem_iInf, mem_range, LinearMap.baseChange_eq_lTensor] using
    SetLike.ext_iff.mp h x

variable {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Finite ι]
    (V : Type*) [AddCommMonoid V] [Module R V] {P : ι → Submodule R W}

local notation "Δ" => (LinearMap.pi fun i ↦ mkQ (P i))

/-- If the diagonal has flat cokernel, the image of the tensor of the
intersection is the intersection of the images of the tensors. -/
theorem range_lTensor_iInf_of_flat_cokernel_pi_mkQ
    [Module.Flat R ((∀ i, W ⧸ P i) ⧸ range Δ)] :
    range ((⨅ i, P i).subtype.lTensor V) = ⨅ i, range ((P i).subtype.lTensor V) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup R
  have he : Function.Exact (⨅ i, P i).subtype Δ := by
    simp only [LinearMap.exact_iff, ker_pi, ker_mkQ, range_subtype]
  rw [← (exact_lTensor_of_flat_quotient_range V he).linearMap_ker_eq]
  have hk (i : ι) := (lTensor_exact V (exact_subtype_mkQ (P i))
    (P i).mkQ_surjective).linearMap_ker_eq
  ext x
  simp only [mem_iInf, ← hk, mem_ker]
  simpa only [zero_tmul] using lTensor_pi_eq_tmul_iff (fun i ↦ (P i).mkQ) x (0 : V) 0

/-- A common representative for every tuple of classes suffices to
commute the intersection with tensoring as an image. -/
theorem range_lTensor_iInf_of_surjective_pi_mkQ (hs : Function.Surjective Δ) :
    range ((⨅ i, P i).subtype.lTensor V) = ⨅ i, range ((P i).subtype.lTensor V) := by
  have : Module.Flat R ((∀ i, W ⧸ P i) ⧸ range Δ) := by
    rw [range_eq_top.mpr hs]
    infer_instance
  exact range_lTensor_iInf_of_flat_cokernel_pi_mkQ V

end Submodule
