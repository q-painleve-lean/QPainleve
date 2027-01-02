/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! # Simultaneous maps out of an adic completion -/

public section

namespace AdicCompletion

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (I : Ideal R) (f : ∀ i, M →ₗ[R] N i)

/-- If simultaneous reduction is bijective at every order, completion
identifies the source with the product of the completed targets. Neither
finite generation of the ideal nor finiteness of the family is required. -/
theorem bijective_pi_map_of_bijective_reduceModIdeal
    (h : ∀ n : ℕ, Function.Bijective fun x ↦ fun i ↦ (f i).reduceModIdeal (I ^ n) x) :
    Function.Bijective (LinearMap.pi fun i ↦ map I (f i)) := by
  constructor
  · intro x y he
    exact ext fun n ↦ (h n).1 (funext fun i ↦ congrArg (fun z ↦ z.val n) (congrFun he i))
  · intro y
    choose x hx using fun n ↦ (h n).2 (fun i ↦ (y i).val n)
    have e (i : ι) (n : ℕ) : (f i).reduceModIdeal (I ^ n) (x n) = (y i).val n :=
      congrFun (hx n) i
    refine ⟨⟨x, ?_⟩, funext fun i ↦ ext (e i)⟩
    intro m n hmn
    apply (h m).1
    funext i
    change (f i).reduceModIdeal (I ^ m) (transitionMap I M hmn (x n)) =
      (f i).reduceModIdeal (I ^ m) (x m)
    have h' := DFunLike.congr_fun (transitionMap_comp_reduceModIdeal I (f i) hmn) (x n)
    simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, e,
      transitionMap_comp_eval_apply] using h'.symm

end AdicCompletion
