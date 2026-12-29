/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
public import TauCeti.RingTheory.Pure.Basic
public import TauCeti.LinearAlgebra.Exact

/-! # Exact presentations of finite intersections after scalar extension -/

public noncomputable section

open Function TensorProduct LinearMap

namespace Function.Exact

variable {ι R W V : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup V] [Module R V] {P : ι → Submodule R W} {f : V →ₗ[R] W}
    (S : Type*) [Ring S] [Algebra R S]

local notation "Dₛ" => LinearMap.pi fun i ↦ Submodule.mkQ (Submodule.baseChange S (P i))

variable (he : Exact f (LinearMap.pi fun i ↦ (P i).mkQ))
    (hs : Surjective (LinearMap.pi fun i ↦ (P i).mkQ))

include he in
/-- Exactness after extension is equivalent to commutation of the
intersection with scalar extension. -/
theorem pi_mkQ_baseChange_iff :
    Exact (f.baseChange S) (Dₛ) ↔ (⨅ i, P i).baseChange S = ⨅ i, (P i).baseChange S := by
  rw [LinearMap.exact_iff, range_baseChange, ← he.linearMap_ker_eq]
  simp only [ker_pi, Submodule.ker_mkQ, eq_comm]

variable [Finite ι]

include he hs in
theorem pi_mkQ_baseChange : Exact (f.baseChange S) (Dₛ) :=
  (he.pi_mkQ_baseChange_iff S).mpr (Submodule.baseChange_iInf_of_surjective_pi_mkQ S P hs)

variable (hi : f.IsPure)

/-- A pure presentation of the recomputed diagonal kernel. -/
def piMkQKerBaseChangeEquiv :
    S ⊗[R] V ≃ₗ[S] ker (Dₛ) :=
  (he.pi_mkQ_baseChange S hs).linearEquivOfInjective
    (show Injective (f.baseChange S) from
      hi.lTensor_injective S)

@[simp] theorem coe_piMkQKerBaseChangeEquiv (x : S ⊗[R] V) :
    (he.piMkQKerBaseChangeEquiv S hs hi x).val = (f.baseChange S) x := by
  unfold piMkQKerBaseChangeEquiv
  simp

@[simp] theorem baseChange_piMkQKerBaseChangeEquiv_symm (x : ker (Dₛ)) :
    f.baseChange S ((he.piMkQKerBaseChangeEquiv S hs hi).symm x) = x.val := by
  unfold piMkQKerBaseChangeEquiv
  simp

end Function.Exact
