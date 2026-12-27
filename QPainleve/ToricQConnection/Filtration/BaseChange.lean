/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Defs
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Arbitrary base change of toric filtrations

The intersection after the first extension is compared with the tensor
product only for positive Euler characteristic. A second extension computes
the intersection anew, even for nonflat maps.
-/

public section

open TensorProduct Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The image of a pure map is a pure submodule. -/
theorem LinearMap.IsPure.range_subtype {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (h : f.IsPure) : f.range.subtype.IsPure := by
  let e := LinearEquiv.ofInjective f h.injective
  have he : f.range.subtype = f ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun x ↦ (LinearEquiv.ofInjective_symm_apply _ x).symm
  rw [he]
  exact h.comp e.symm.isPure

section Tower

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T]

/-- Recomputing an intersection after two extensions agrees with recomputing
it after the composite. No preservation of the original intersection is needed. -/
theorem Submodule.map_cancelBaseChange_iInf_baseChange (U : ι → Submodule R M) :
    (⨅ i, ((U i).baseChange S).baseChange T).map
      (AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap =
      ⨅ i, (U i).baseChange T := by
  let e := AlgebraTensorModule.cancelBaseChange R S T T M
  refine ((orderIsoMapComap e).map_iInf _).trans ?_
  exact iInf_congr fun i ↦ map_cancelBaseChange_baseChange_baseChange (U i) T

namespace QPainleve.ToricQConnection

/-- Two consecutive scalar extensions satisfy the same window conditions
when both the first and the composite extensions do. -/
theorem WindowCondition.baseChange {χ : ℤ} {U : ι → Submodule R M}
    (hs : WindowCondition S χ U) (ht : WindowCondition T χ U) :
    WindowCondition T χ (fun i ↦ (U i).baseChange S) := by
  have he (h : 0 < χ) : Nonempty ((S ⊗[R] ↥(⨅ i, U i)) ≃ₗ[S] ↥(⨅ i, (U i).baseChange S)) := by
    rw [← hs.comparison h]
    exact ⟨LinearEquiv.ofInjective _ ((hs.injective h).baseChange S).injective⟩
  have hi := map_injective_of_injective
    (AlgebraTensorModule.cancelBaseChange R S T T M).injective
  constructor
  · intro h
    have := hs.finite h
    exact Module.Finite.equiv (he h).some
  · intro h
    have := hs.projective h
    exact Module.Projective.of_equiv (he h).some
  · intro h p
    have := hs.finite h
    have := hs.projective h
    rw [← Module.rankAtStalk_eq_of_equiv (he h).some, Module.rankAtStalk_baseChange]
    exact hs.rank h _
  · intro h
    rw [← hs.comparison h]
    exact ((hs.injective h).baseChange S).range_subtype
  · intro h
    apply hi
    rw [← hs.comparison h, map_cancelBaseChange_baseChange_baseChange,
      map_cancelBaseChange_iInf_baseChange, ht.comparison h]
  · intro h
    apply hi
    rw [Submodule.map_bot, map_cancelBaseChange_iInf_baseChange, ht.vanish h]

end QPainleve.ToricQConnection

end Tower
