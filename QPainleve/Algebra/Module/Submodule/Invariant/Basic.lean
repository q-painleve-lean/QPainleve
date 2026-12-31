/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Algebra.Algebra.Hom
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Generation of invariant submodules -/

public section

open scoped Pointwise
open Submodule

/-- A unit acts onto every submodule invariant under the monoid action. -/
theorem MonoidHom.map_eq_self_of_isUnit {R A M : Type*} [Semiring R] [Monoid A]
    [AddCommMonoid M] [Module R M] (a : A →* Module.End R M)
    {U : Submodule R M} (hU : ∀ c, U ∈ (a c).invtSubmodule)
    {c : A} (hc : IsUnit c) : U.map (a c) = U := by
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv R M (Units.map a hc.unit)
  exact (Submodule.map_equiv_eq_iff_mapsTo e U U).mpr ⟨hU _, hU _⟩

namespace AlgHom

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] (a : A →ₐ[R] Module.End R M)

/-- The image of the action on the full algebra and a submodule is the least
invariant submodule containing it. -/
theorem isLeast_map₂_top (U : Submodule R M) :
    IsLeast {V : Submodule R M | (∀ c, V ∈ (a c).invtSubmodule) ∧ U ≤ V}
      (map₂ a.toLinearMap ⊤ U) := by
  let := Module.compHom M a.toRingHom
  let := a.isScalarTower_compHom (M := M)
  rw [map₂_eq_span_image2]
  change IsLeast _ (span R ((Set.univ : Set A) • (↑U : Set M)))
  rw [span_smul_of_span_eq_top span_univ]
  refine ⟨⟨fun c _ hx ↦ (span A (↑U : Set M)).smul_mem c hx, subset_span⟩, ?_⟩
  intro V hV
  let W : Submodule A M := { V.toAddSubmonoid with smul_mem' := fun c _ hx ↦ hV.1 c hx }
  exact (show span A (↑U : Set M) ≤ W from span_le.mpr hV.2)

end AlgHom
