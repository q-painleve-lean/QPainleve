/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
public import TauCeti.LinearAlgebra.Exact

/-! # Exact presentations of finite intersections after scalar extension -/

public noncomputable section

open Function TensorProduct LinearMap

namespace Function.Exact

variable {ι R W V : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup V] [Module R V] {P : ι → Submodule R W} {f : V →ₗ[R] W}
    (S : Type*) [Ring S] [Algebra R S]

local notation "D" => LinearMap.pi fun i ↦ Submodule.mkQ (P i)
local notation "Dₛ" => LinearMap.pi fun i ↦ Submodule.mkQ (Submodule.baseChange S (P i))

variable [Finite ι] (he : Exact f (LinearMap.pi fun i ↦ (P i).mkQ))
    (hs : Surjective (LinearMap.pi fun i ↦ (P i).mkQ))

include he in
/-- A flat diagonal cokernel suffices for exactness after arbitrary scalar extension. -/
theorem pi_mkQ_baseChange_of_flat_cokernel
    [Module.Flat R ((∀ i, W ⧸ P i) ⧸ LinearMap.range (D))] :
    Exact (f.baseChange S) (Dₛ) := by
  rw [LinearMap.exact_iff, range_baseChange, ← he.linearMap_ker_eq]
  simpa only [ker_pi, Submodule.ker_mkQ] using
    (Submodule.baseChange_iInf_of_flat_cokernel_pi_mkQ S P).symm

include he hs in
/-- A surjective diagonal has zero cokernel, so the presentation stays exact. -/
theorem pi_mkQ_baseChange : Exact (f.baseChange S) (Dₛ) := by
  rw [LinearMap.exact_iff, range_baseChange, ← he.linearMap_ker_eq]
  simpa only [ker_pi, Submodule.ker_mkQ] using
    (Submodule.baseChange_iInf_of_surjective_pi_mkQ S P hs).symm

variable [Module.Flat R ((∀ i, W ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ))]
    (hi : Injective (f.baseChange S))

/-- If the presentation map stays injective over `S`, it identifies the recomputed kernel. -/
def piMkQKerBaseChangeEquiv :
    S ⊗[R] V ≃ₗ[S] ker (Dₛ) :=
  (he.pi_mkQ_baseChange_of_flat_cokernel S).linearEquivOfInjective hi

@[simp] theorem coe_piMkQKerBaseChangeEquiv (x : S ⊗[R] V) :
    (he.piMkQKerBaseChangeEquiv S hi x).val = (f.baseChange S) x := by
  unfold piMkQKerBaseChangeEquiv
  simp

@[simp] theorem baseChange_piMkQKerBaseChangeEquiv_symm (x : ker (Dₛ)) :
    f.baseChange S ((he.piMkQKerBaseChangeEquiv S hi).symm x) = x.val := by
  unfold piMkQKerBaseChangeEquiv
  simp

end Function.Exact
