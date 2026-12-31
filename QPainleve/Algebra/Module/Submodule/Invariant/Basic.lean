/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Generation and transport of invariant submodules -/

public section

open scoped Pointwise
open Submodule

namespace AlgHom

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] (a : A →ₐ[R] Module.End R M)

/-- The image of the action on the full algebra and a submodule is the least
invariant submodule containing it. -/
theorem isLeast_map₂_top (U : Submodule R M) :
    IsLeast {V : Submodule R M | (∀ c, V ∈ (a c).invtSubmodule) ∧ U ≤ V}
      (map₂ a.toLinearMap ⊤ U) := by
  let := Module.compHom M a.toRingHom
  let : IsScalarTower R A M := ⟨fun r b x ↦ show a (r • b) x = r • a b x by rw [map_smul]; rfl⟩
  rw [map₂_eq_span_image2]
  change IsLeast _ (span R ((Set.univ : Set A) • (↑U : Set M)))
  rw [span_smul_of_span_eq_top span_univ]
  refine ⟨⟨fun c _ hx ↦ (span A (↑U : Set M)).smul_mem c hx, subset_span⟩, ?_⟩
  intro V hV
  let W : Submodule A M := { V.toAddSubmonoid with smul_mem' := fun c _ hx ↦ hV.1 c hx }
  exact (show span A (↑U : Set M) ≤ W from span_le.mpr hV.2)

/-- A unit fixes a submodule preserved by both the unit and its inverse. -/
theorem map_eq_of_mem_invtSubmodule (c : Aˣ) {V : Submodule R M}
    (hc : V ∈ (a c).invtSubmodule) (hi : V ∈ (a ↑c⁻¹).invtSubmodule) :
    V.map (a c) = V := by
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv R M (Units.map a.toMonoidHom c)
  exact le_antisymm ((Module.End.mem_invtSubmodule_iff_map_le _).mp hc)
    ((Module.End.mem_invtSubmodule_symm_iff_le_map (f := e)).mp hi)

end AlgHom
