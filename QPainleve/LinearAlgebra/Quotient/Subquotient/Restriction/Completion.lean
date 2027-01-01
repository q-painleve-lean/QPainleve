/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Powers
public import QPainleve.RingTheory.AdicCompletion.Simultaneous
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Length
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Completing an intersection by simultaneous restriction

First-order lifting gives a product decomposition at every order and
hence on completions. In particular a finite projective intersection
gives finite projective completed factors even if the individual
submodules are not finitely generated.
-/

public noncomputable section

open scoped Pointwise
open AdicCompletion

namespace Submodule.Subquotient

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (P : ι → Submodule R M) (z : R)
    (hz : Function.Injective fun x : M ↦ z • x)
    (he : Nonempty ι ∨ Function.Surjective fun x : M ↦ z • x)
    (hs : Function.Surjective (restriction P (fun i ↦ z • P i)))

local notation "I" => Ideal.span (singleton z : Set R)
local notation "U" => (⨅ i, P i)
local notation "f(" i ")" => Submodule.inclusion (iInf_le P i)

include hz he hs in
/-- Simultaneous restriction at every order in the quotients used by completion. -/
theorem bijective_pi_reduceModIdeal_inclusion (n : ℕ) :
    Function.Bijective fun x ↦ fun i ↦ (f(i)).reduceModIdeal ((I) ^ n) x := by
  let e := (quotEquivOfEq _ _ (show ((I) ^ n • ⊤ : Submodule R ↥U) = z ^ n • ⊤ by
    rw [Ideal.span_singleton_pow, ideal_span_singleton_smul])).trans
      ((quotSMulTopEquivPi P z hz he hs n).trans (LinearEquiv.piCongrRight fun i ↦
        quotEquivOfEq _ _ (show (z ^ n • P i).comap (P i).subtype =
          ((I) ^ n • ⊤ : Submodule R (P i)) by
            rw [Ideal.span_singleton_pow, ideal_span_singleton_smul, ← map_lsmul_eq_smul,
              TauCeti.comap_subtype_map_lsmul, TauCeti.range_lsmul_eq_smul_top])))
  suffices (fun x ↦ fun i ↦ (f(i)).reduceModIdeal ((I) ^ n) x) = e by
    rw [this]
    exact e.bijective
  funext x i
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  simp only [e, LinearEquiv.trans_apply, quotEquivOfEq_mk, LinearEquiv.piCongrRight_apply,
    quotSMulTopEquivPi_mk, LinearMap.reduceModIdeal_apply]
  rfl

/-- The completion of the intersection splits by the canonical inclusions. -/
def adicCompletionEquivPi (hz : Function.Injective fun x : M ↦ z • x)
    (he : Nonempty ι ∨ Function.Surjective fun x : M ↦ z • x)
    (hs : Function.Surjective (restriction P (fun i ↦ z • P i))) :
    AdicCompletion I ↥U ≃ₗ[AdicCompletion I R] ∀ i, AdicCompletion I (P i) :=
  LinearEquiv.ofBijective (LinearMap.pi fun i ↦ AdicCompletion.map I f(i))
    (bijective_pi_map_of_bijective_reduceModIdeal I _ (bijective_pi_reduceModIdeal_inclusion
      P z hz he hs))

local notation "E" => adicCompletionEquivPi P z hz he hs

@[simp] theorem adicCompletionEquivPi_apply (x : AdicCompletion I ↥U) (i : ι) :
    E x i = AdicCompletion.map I f(i) x := by
  rw [adicCompletionEquivPi, LinearEquiv.ofBijective_apply, LinearMap.pi_apply]

@[simp↓] theorem adicCompletionEquivPi_of (x : ↥U) (i : ι) :
    E (of I _ x) i = of I _ (f(i) x) := by
  rw [adicCompletionEquivPi_apply, map_of]

@[simp] theorem map_inclusion_adicCompletionEquivPi_symm (x) (i : ι) :
    AdicCompletion.map I f(i) ((E).symm x) = x i := by
  rw [← adicCompletionEquivPi_apply P z hz he hs, LinearEquiv.apply_symm_apply]

include hz hs in
/-- Finite projectivity of the intersection descends to each completed row. -/
theorem finite_projective_adicCompletion [Module.Finite R ↥U] [Module.Projective R ↥U] (i : ι) :
    Module.Finite (AdicCompletion I R) (AdicCompletion I (P i)) ∧
      Module.Projective (AdicCompletion I R) (AdicCompletion I (P i)) := by
  classical
  let e := (LinearEquiv.ofBijective (ofTensorProduct I ↥U)
    (ofTensorProduct_bijective_of_finite_projective I ↥U)).trans
      (adicCompletionEquivPi P z hz (.inl ⟨i⟩) hs)
  have := Module.Finite.equiv e
  have := Module.Projective.of_equiv e
  let N := fun j ↦ AdicCompletion I (P j)
  exact ⟨Module.Finite.of_surjective _ (LinearMap.proj_surjective (φ := N) i),
    Module.Projective.of_split _ _ (LinearMap.proj_comp_single_same (AdicCompletion I R) N i)⟩

end Submodule.Subquotient
