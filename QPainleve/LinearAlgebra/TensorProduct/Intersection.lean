/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Pure.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import QPainleve.LinearAlgebra.Quotient.Prod.Basic

/-!
# Recomputed intersections in towers of algebras

Cancellation of a scalar extension transports the intersection of the new
submodules, even when the original intersection does not commute with extension.
Vanishing can therefore be tested after a pure extension, including
for infinitely many submodules.
-/

public section

open TensorProduct

namespace Submodule

/-- If two submodules span the ambient module, their intersection commutes
with arbitrary base change. -/
theorem baseChange_inf_of_sup_eq_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (S : Type*) [Ring S] [Algebra R S] {N N' : Submodule R M}
    (h : N ⊔ N' = ⊤) :
    (N ⊓ N').baseChange S = N.baseChange S ⊓ N'.baseChange S := by
  rw [← ker_baseChange_mkQ_prod_mkQ, LinearMap.ker_baseChange_of_surjective S _
    ((surjective_prod_mkQ_iff N N').mpr h), LinearMap.ker_prod, ker_mkQ, ker_mkQ]

section

variable {ι : Sort*} {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (S : Type*) [Semiring S] [Algebra R S] {P : ι → Submodule R M}

local notation "L" => (⨅ i, P i)

/-- The tensor of an embedded intersection is the recomputed intersection
whenever the two image submodules agree. -/
noncomputable def iInfEquivOfEq (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S)) :
    S ⊗[R] ↥L ≃ₗ[S] ↥(⨅ i, (P i).baseChange S) :=
  ((L).baseChangeEquivOfInjective hi).trans (LinearEquiv.ofEq _ _ he)

@[simp] theorem iInfEquivOfEq_tmul (he : (L).baseChange S = ⨅ i, (P i).baseChange S)
    (hi : Function.Injective ((L).subtype.lTensor S)) (s : S) (x : ↥L) :
    (iInfEquivOfEq S he hi (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] x.val := by
  simp [iInfEquivOfEq]

end

section

variable {ι : Sort*} {R S T M : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [AddCommMonoid M] [Module R M] [Algebra R S] [Algebra S T] [Algebra R T]
  [IsScalarTower R S T]

/-- Recomputing an intersection after two extensions agrees with recomputing
it after the composite. No preservation of the original intersection is needed. -/
theorem map_cancelBaseChange_iInf_baseChange (U : ι → Submodule R M) :
    (⨅ i, ((U i).baseChange S).baseChange T).map
      (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap =
      ⨅ i, (U i).baseChange T := by
  let e := AlgebraTensorModule.cancelBaseChange R S T T M
  refine ((orderIsoMapComap e).map_iInf _).trans ?_
  exact iInf_congr fun i ↦ map_cancelBaseChange_baseChange_baseChange (U i) T

end

variable {R S T M : Type*} [CommSemiring R] [CommRing S] [CommRing T] [AddCommMonoid M]
    [Module R M] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- A pure extension detects containment of a recomputed intersection in an
extended submodule. The family need not be finite. -/
theorem iInf_baseChange_le_of_tower {ι : Sort*} (hp : (Algebra.linearMap S T).IsPure)
    {U : ι → Submodule R M} {W : Submodule R M}
    (h : (⨅ i, (U i).baseChange T) ≤ W.baseChange T) :
    (⨅ i, (U i).baseChange S) ≤ W.baseChange S := by
  have he : (⨅ i, ((U i).baseChange S).baseChange T) ≤ (W.baseChange S).baseChange T := by
    apply (map_le_map_iff_of_injective
      (AlgebraTensorModule.cancelBaseChange R S T T M).injective _ _).mp
    rw [map_cancelBaseChange_iInf_baseChange, map_cancelBaseChange_baseChange_baseChange]
    exact h
  intro x hx
  apply (one_tmul_mem_baseChange_iff_of_isPure hp _ x).mp
  exact he ((mem_iInf _).mpr fun i ↦ tmul_mem_baseChange_of_mem 1 ((mem_iInf _).mp hx i))

/-- If the intersection vanishes over a pure extension of S, then
it already vanishes over S. The index set can be infinite. -/
theorem iInf_baseChange_eq_bot_of_tower {ι : Sort*}
    (hp : (Algebra.linearMap S T).IsPure)
    {U : ι → Submodule R M} (h : (⨅ i, (U i).baseChange T) = ⊥) :
    (⨅ i, (U i).baseChange S) = ⊥ := by
  apply eq_bot_iff.mpr
  rw [← baseChange_bot (R := R) (M := M) S]
  apply iInf_baseChange_le_of_tower hp
  rw [baseChange_bot, h]

/-- Compatibility of a finite intersection with extension to S may be
checked after any faithfully flat extension of S. -/
theorem baseChange_iInf_eq_iff_of_tower {ι : Type*} [Finite ι] [Module.FaithfullyFlat S T]
    (U : ι → Submodule R M) :
    (⨅ i, U i).baseChange S = ⨅ i, (U i).baseChange S ↔
      (⨅ i, U i).baseChange T = ⨅ i, (U i).baseChange T := by
  constructor
  · intro h
    have he := congrArg (Submodule.baseChange T) h
    rw [baseChange_iInf_of_flat T] at he
    rw [← map_cancelBaseChange_baseChange_baseChange (K := S),
      ← map_cancelBaseChange_iInf_baseChange (S := S), he]
  · intro h
    exact le_antisymm (le_iInf fun i ↦ baseChange_mono S (iInf_le _ i))
      (iInf_baseChange_le_of_tower (Module.FaithfullyFlat.isPure_linearMap S T) h.ge)

end Submodule
