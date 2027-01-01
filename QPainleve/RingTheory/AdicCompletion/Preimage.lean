/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
public import QPainleve.RingTheory.QuotSMulTop.Preimage
import TauCeti.RingTheory.AdicCompletion.Map

/-!
# Completing the preimage of a lattice

Let a scalar act surjectively on the source and injectively on the
target. If a map approximates a submodule modulo that scalar, restricting
to its preimage induces isomorphisms on all reductions and on completions.
In particular the map itself need not be injective.
-/

public noncomputable section

open scoped Pointwise
open Submodule Function

namespace LinearMap

variable {R W M : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup M] [Module R M] {r : R} (f : W →ₗ[R] M) {L : Submodule R M}
    (hw : Surjective (fun x : W ↦ r • x)) (hm : IsSMulRegular M r)
    (h : L ≤ range f ⊔ r • L)

local notation "g" => submoduleComap f L

include hw hm h

/-- Completion of the preimage maps bijectively to completion of the submodule,
even when the latter submodule is not complete. -/
theorem bijective_adicCompletion_map_submoduleComap :
    Bijective (AdicCompletion.map (Ideal.span {r}) g) :=
  (hm.submodule L r).bijective_adicCompletion_map
    (f.bijective_quotSMulTop_map_submoduleComap_of_le_range_sup_smul hw hm h)

variable [IsAdicComplete (Ideal.span {r}) L]

/-- Completing the preimage recovers the complete submodule, with the
extension of the original restricted map as comparison. -/
def adicCompletionComapEquiv : AdicCompletion (Ideal.span {r}) (L.comap f) ≃ₗ[R] L :=
  ((LinearEquiv.ofBijective (AdicCompletion.map (Ideal.span {r}) (g))
    (f.bijective_adicCompletion_map_submoduleComap hw hm h)).restrictScalars R).trans
    (AdicCompletion.ofLinearEquiv (Ideal.span {r}) L).symm

@[simp] theorem adicCompletionComapEquiv_of (x : L.comap f) :
    f.adicCompletionComapEquiv hw hm h (AdicCompletion.of _ _ x) = ⟨f x, x.property⟩ := by
  rw [adicCompletionComapEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.ofBijective_apply, AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  rfl

@[simp] theorem of_adicCompletionComapEquiv (x : AdicCompletion (Ideal.span {r}) (L.comap f)) :
    AdicCompletion.of _ _ (f.adicCompletionComapEquiv hw hm h x) =
      AdicCompletion.map (Ideal.span {r}) g x := by
  rw [adicCompletionComapEquiv, LinearEquiv.trans_apply, AdicCompletion.of_ofLinearEquiv_symm,
    LinearEquiv.restrictScalars_apply, LinearEquiv.ofBijective_apply]

/-- The comparison is natural in maps on the preimages and on the
submodules that agree on the restricted expansions. -/
theorem adicCompletionComapEquiv_map {V N : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
    {f' : V →ₗ[R] N} {L' : Submodule R N} [IsAdicComplete (Ideal.span {r}) L']
    (hv : Surjective (fun x : V ↦ r • x)) (hn : IsSMulRegular N r)
    (h' : L' ≤ range f' ⊔ r • L')
    (u : L.comap f →ₗ[R] L'.comap f') (b : L →ₗ[R] L')
    (he : ∀ x : L.comap f, f' (u x) = (b ⟨f x, x.property⟩ : N))
    (x : AdicCompletion (Ideal.span {r}) (L.comap f)) :
    f'.adicCompletionComapEquiv hv hn h' (AdicCompletion.map (Ideal.span {r}) u x) =
      b (f.adicCompletionComapEquiv hw hm h x) := by
  have hc : f'.submoduleComap L' ∘ₗ u = b ∘ₗ g :=
    LinearMap.ext fun y ↦ Subtype.ext (he y)
  apply AdicCompletion.of_injective (Ideal.span {r}) L'
  rw [of_adicCompletionComapEquiv, ← AdicCompletion.map_of, of_adicCompletionComapEquiv]
  exact LinearMap.congr_fun (AdicCompletion.map_comp_eq_comp_map _ hc) x

end LinearMap
