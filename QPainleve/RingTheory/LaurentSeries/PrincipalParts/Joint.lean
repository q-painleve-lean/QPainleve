/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Completion
import TauCeti.LinearAlgebra.Pi

/-! # Joint completion of Laurent preimages

If the product of the bounds and the joint expansion have the same Laurent span,
completion of the joint preimage splits via the inclusions into each preimage.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries LaurentPolynomial Polynomial
open Submodule Function

attribute [local instance] QPainleve.laurentPolynomial_isScalarTower_of_laurentSeries

namespace LinearMap

variable {R W ι : Type*} [CommRing R] [AddCommGroup W]
    [Module R[X] W] [Module R[T;T⁻¹] W] [IsScalarTower R[X] R[T;T⁻¹] W]
    {A : ι → Type*} [∀ a, AddCommGroup (A a)] [∀ a, Module R[X] (A a)]
    [∀ a, Module R[T;T⁻¹] (A a)] [∀ a, Module R⟦X⟧ (A a)] [∀ a, Module R⸨X⸩ (A a)]
    [∀ a, IsScalarTower R[X] R⟦X⟧ (A a)] [∀ a, IsScalarTower R[T;T⁻¹] R⸨X⸩ (A a)]
    [∀ a, IsScalarTower R⟦X⟧ R⸨X⸩ (A a)] (f : ∀ a, W →ₗ[R[T;T⁻¹]] A a)
    (L : ∀ a, Submodule R⟦X⟧ (A a))

local notation "I" => Ideal.span {(Polynomial.X : R[X])}
local notation "C(" a ")" => Submodule.comap (LinearMap.restrictScalars R[X] (f a))
  (Submodule.restrictScalars R[X] (L a))
local notation "B" => Submodule.pi Set.univ L
local notation "J" => Submodule.comap (LinearMap.restrictScalars R[X] (LinearMap.pi f))
  (Submodule.restrictScalars R[X] (B))

/-- The joint Laurent preimage satisfies every individual bound. -/
theorem laurentPreimage_pi_le (a : ι) : J ≤ C(a) :=
  fun _ hx ↦ (Submodule.mem_pi.mp hx) a (Set.mem_univ _)

variable {L} [Finite ι] (hL : span R⸨X⸩ (Submodule.pi Set.univ L : Set (∀ a, A a)) =
    span R⸨X⸩ (Set.range (LinearMap.pi f)))

include hL in
/-- The inclusion maps are jointly bijective on completions, without requiring the
Laurent expansion to be injective or the bounds to be complete. -/
theorem bijective_pi_adicCompletion_map_inclusion_laurentPreimage :
    Bijective (fun x : AdicCompletion I (J) ↦
      fun a ↦ AdicCompletion.map I (inclusion (laurentPreimage_pi_le f L a)) x) := by
  classical
  let := Fintype.ofFinite ι
  let g := fun a ↦ AdicCompletion.map I
    (((f a).restrictScalars R[X]).submoduleComap ((L a).restrictScalars R[X]))
  have hg (a : ι) : Bijective (g a) := by
    apply bijective_adicCompletion_map_laurentPreimage
    let e : (∀ a, A a) →ₗ[R⸨X⸩] A a := LinearMap.proj a
    have he : e '' (B : Set (∀ a, A a)) = (L a : Set (A a)) := by
      rw [coe_pi]
      exact Set.eval_image_univ_pi (i := a) ⟨0, fun j _ ↦ (L j).zero_mem⟩
    rw [← he, ← Submodule.map_span, hL, Submodule.map_span, ← Set.range_comp]
    rfl
  have hb := bijective_adicCompletion_map_laurentPreimage (LinearMap.pi f) hL
  let e : (B).restrictScalars R[X] ≃ₗ[R[X]] ∀ a, (L a).restrictScalars R[X] :=
    Submodule.piEquiv fun a ↦ (L a).restrictScalars R[X]
  let d := AdicCompletion.piEquivOfFintype I (fun a ↦ ↥((L a).restrictScalars R[X]))
  apply ((Bijective.piMap hg).of_comp_iff' _).mp
  convert d.bijective.comp ((AdicCompletion.congr I e).bijective.comp hb) using 1
  funext x a
  change g a (AdicCompletion.map I _ x) = d (AdicCompletion.congr I e
    (AdicCompletion.map I (((LinearMap.pi f).restrictScalars R[X]).submoduleComap
      ((B).restrictScalars R[X])) x)) a
  simp only [g, d, AdicCompletion.piEquivOfFintype_apply, AdicCompletion.pi,
    LinearMap.pi_apply, AdicCompletion.congr_apply, AdicCompletion.map_comp_apply]
  congr 2
  ext y
  simp only [e, LinearMap.comp_apply, LinearMap.proj_apply]
  erw [coe_piEquiv_apply]
  rfl

/-- Completing the joint Laurent preimage gives the product of completed preimages. -/
def laurentPreimageCompletionPiEquiv
    (hL : span R⸨X⸩ (B : Set (∀ a, A a)) = span R⸨X⸩ (Set.range (LinearMap.pi f))) :
    AdicCompletion I (J) ≃ₗ[R[X]] ∀ a, AdicCompletion I C(a) :=
  LinearEquiv.ofBijective
    (LinearMap.pi fun a ↦ (AdicCompletion.map I
      (inclusion (laurentPreimage_pi_le f L a))).restrictScalars R[X])
    (bijective_pi_adicCompletion_map_inclusion_laurentPreimage f hL)

@[simp] theorem laurentPreimageCompletionPiEquiv_apply (x : AdicCompletion I (J)) (a : ι) :
    laurentPreimageCompletionPiEquiv f hL x a =
      AdicCompletion.map I (inclusion (laurentPreimage_pi_le f L a)) x := by rfl

end LinearMap
