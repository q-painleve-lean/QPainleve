/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Fiber.Single
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Gluing

/-!
# Perfect gluing fibres and diagonal indices

The local modules and the common module can all be infinite-dimensional.
The two defects are exactly the cohomology of the gluing fibre, with
opposite contributions to its Euler characteristic.
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
open TauCeti.DerivedDeRham LinearMap Function

universe u w

namespace LinearMap

variable {ι W : Type u} {K : Type*} [Ring K] [AddCommGroup W] [Module K W]
    {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] (p : ∀ i, M i →ₗ[K] W)

local notation "G" => ModuleCat.ofHom (gluingDifference p)
local notation "D" => LinearMap.pi fun i ↦ Submodule.mkQ (LinearMap.range (p i))

variable {U : DerivedCategory (ModuleCat.{u} K)}
    {g : U ⟶ (singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K (W × ∀ i, M i))}
    {δ : (singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K (ι → W)) ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk g
      ((singleFunctor (ModuleCat.{u} K) 0).map (ModuleCat.ofHom (gluingDifference p))) δ ∈
        distTriang _)

include hT

theorem homologyEulerChar_gluingDifference [Nontrivial K] :
    homologyEulerChar U = (gluingDifference p).index := by
  simpa using homologyEulerChar_fiber_singleFunctor_map (G) 0 hT

theorem isPerfect_gluingDifference_iff [IsSemisimpleRing K] :
    IsPerfect K U ↔ Module.Finite K (ker (gluingDifference p)) ∧
      Module.Finite K ((ι → W) ⧸ range (gluingDifference p)) :=
  isPerfect_fiber_singleFunctor_map_iff (G) 0 hT

/-- Injective restriction maps identify the two defects separately with
those of the simultaneous quotient map. -/
theorem isPerfect_gluingDifference_iff_of_injective [IsSemisimpleRing K]
    (hp : ∀ i, Injective (p i)) :
    IsPerfect K U ↔ Module.Finite K (ker (D)) ∧
      Module.Finite K ((∀ i, W ⧸ range (p i)) ⧸ range (D)) := by
  rw [isPerfect_gluingDifference_iff p hT,
    Module.Finite.equiv_iff (kerGluingDifferenceEquiv p hp),
    Module.Finite.equiv_iff (cokernelGluingDifferenceEquiv p)]

theorem homologyEulerChar_gluingDifference_of_injective [Nontrivial K]
    (hp : ∀ i, Injective (p i)) :
    homologyEulerChar U = (D).index :=
  (homologyEulerChar_gluingDifference p hT).trans (index_gluingDifference_of_injective p hp)

/-- If a restriction has kernel, the product of all such kernels supplies
the correction to the diagonal index. -/
theorem homologyEulerChar_gluingDifference_eq_add [StrongRankCondition K]
    [HasRankNullity.{u} K] [Module.Finite K (ker (gluingDifference p))] :
    homologyEulerChar U = (D).index + Module.finrank K (∀ i, ker (p i)) := by
  rw [homologyEulerChar_gluingDifference p hT, index_gluingDifference_eq_add_finrank_ker]

end LinearMap
