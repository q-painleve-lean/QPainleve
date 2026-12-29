/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision

/-! # Restriction to an open containing every codimension-one point -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- Restriction recovers every coefficient as long as no prime divisor is missed. -/
theorem CodimensionOnePoint.mapOfIsOpenImmersion_bijective
    (hj : ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j) :
    Function.Bijective (mapOfIsOpenImmersion j) :=
  ⟨mapOfIsOpenImmersion_injective j, fun p ↦ (mem_range_mapOfIsOpenImmersion j).mpr (hj p)⟩

/-- Restriction along an open immersion is a bijection of Weil divisor groups
if the image contains all codimension-one points. -/
theorem WeilDivisor.pullback_bijective_of_forall_mem_range
    (hj : ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j) :
    Function.Bijective (pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j)) := by
  obtain ⟨hi, hs⟩ := CodimensionOnePoint.mapOfIsOpenImmersion_bijective j hj
  exact ⟨Function.LeftInverse.injective
    (g := pushforward (CodimensionOnePoint.mapOfIsOpenImmersion j))
    (fun D ↦ pushforward_pullback_of_support_subset hi D fun p _ ↦ hs p),
    fun D ↦ ⟨_, pullback_pushforward hi D⟩⟩

namespace LineBundleClass

variable [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- Restriction identifies the Picard groups across a complement of codimension
at least two on a locally factorial integral Noetherian scheme. -/
theorem pullback_bijective_of_forall_mem_range
    (hj : ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j) :
    Function.Bijective (pullback j) := by
  refine ⟨fun a b hab ↦ div_eq_one.mp ?_, pullback_surjective_of_isOpenImmersion j⟩
  have he : pullback j (a / b) = 1 := by rw [pullback_div, div_eq_one, hab]
  simpa [hj] using (pullback_eq_one_iff_mem_closure_of_isOpenImmersion j).mp he

end LineBundleClass

end TauCeti.AlgebraicGeometry
