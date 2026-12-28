/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.Semilinear

/-! # Forward invariant subspaces for a semilinear action -/

public section

open scoped Pointwise

namespace Submodule

variable {K D M : Type*} [Semiring K] [DivisionRing D] [SMul K D]
    [AddCommGroup M] [Module K M] [Module D M] [IsScalarTower K D M]

/-- A forward invariant finite-dimensional subspace for a semilinear automorphism
is stable in both directions. The twist must be surjective. -/
theorem smul_restrictScalars_eq_of_mapsTo {σ : D →+* D} [RingHomSurjective σ]
    (V : Submodule D M) [FiniteDimensional D V] {F : M ≃ₗ[K] M}
    (hs : ∀ a x, F (a • x) = σ a • F x) (hV : Set.MapsTo F V V) :
    F • V.restrictScalars K = V.restrictScalars K := by
  let f : M →ₛₗ[σ] M := { F.toAddEquiv.toAddMonoidHom with map_smul' := hs }
  have e := LinearMap.surjective_of_injectiveₛₗ (f := f.restrict (p := V) (q := V) hV)
    (fun x y h ↦ Subtype.ext (F.injective (congrArg Subtype.val h)))
  ext x
  rw [mem_smul_pointwise_iff_exists]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hV hy
  · obtain ⟨y, hy⟩ := e ⟨x, hx⟩
    exact ⟨y, y.property, congrArg Subtype.val hy⟩

end Submodule
