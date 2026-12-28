/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Pi
import QPainleve.LinearAlgebra.End.CoefficientSeparation

/-! # Images under separated families of finitely supported coefficients -/

public section

open Finsupp Submodule

namespace Module.End

variable {ι J R M V : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] {D : J → Module.End R M} {c : J → ι → R}
    {f : M →ₗ[R] (ι →₀ V)} {P : Submodule R M}

/-- The direct-sum version of map_pi_eq_pi_of_separated. The coordinates
are automatically finitely supported and the index type is arbitrary. -/
theorem map_finsupp_eq_submodule_of_separated
    (hP : ∀ j, ∀ x ∈ P, D j x ∈ P)
    (he : ∀ j i, ∀ x ∈ P, f (D j x) i = c j i • f x i)
    (hs : ∀ i k, k ≠ i → ∃ j, IsUnit (c j i - c j k)) :
    P.map f = Finsupp.submodule (fun i ↦
      P.map ((FunLike.evalLinearMap R (ι →₀ V) i).comp f)) := by
  classical
  let e (i : ι) := (FunLike.evalLinearMap R (ι →₀ V) i).comp f
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (mem_submodule_iff _ _).mpr fun i ↦ ⟨x, hx, rfl⟩
  rw [submodule_eq_iSup]
  refine iSup_le fun i ↦ map_le_iff_le_comap.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, h⟩ := exists_isolating_vector (e := e) (c := c) hP he i x hx
    (f x).hasFiniteSupport (fun k hk _ ↦ hs i k hk)
  refine ⟨y, hy, Finsupp.ext fun k ↦ ?_⟩
  rw [lsingle_apply, coe_single]
  exact congrFun h k

/-- Independent surjectivity of the coordinates implies surjectivity onto
the direct sum when the operators separate pairs of weights. -/
theorem surjective_finsupp_of_separated
    (he : ∀ j i x, f (D j x) i = c j i • f x i)
    (hs : ∀ i k, k ≠ i → ∃ j, IsUnit (c j i - c j k))
    (hf : ∀ i, Function.Surjective fun x ↦ f x i) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top, ← Submodule.map_top,
    map_finsupp_eq_submodule_of_separated (D := D) (c := c) (fun _ _ _ ↦ mem_top)
      (fun j i x _ ↦ he j i x) hs]
  simp only [Submodule.map_top]
  rw [← Finsupp.submodule_top (α := ι) (M := V)]
  exact congrArg Finsupp.submodule (funext fun i ↦ LinearMap.range_eq_top.mpr (hf i))

end Module.End
