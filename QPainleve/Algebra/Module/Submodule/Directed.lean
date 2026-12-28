/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Set.Finite.Lattice

/-! # Common bounds for finitely many increasing families of submodules -/

public section

namespace Submodule

variable {R M I J : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Finite I] [Preorder J] [IsDirectedOrder J] [Nonempty J]

/-- A directed union commutes with the intersection of finitely many increasing families.
The same upper bound works for every factor of the intersection. -/
theorem iSup_iInf_eq_iInf_iSup_of_monotone {P : J → I → Submodule R M} (h : Monotone P) :
    (⨆ j, ⨅ i, P j i) = ⨅ i, ⨆ j, P j i := by
  apply SetLike.coe_injective
  rw [coe_iSup_of_directed _
    (show Monotone fun j ↦ ⨅ i, P j i from fun _ _ e ↦ iInf_mono (h e)).directed_le]
  have hi (i : I) := coe_iSup_of_directed _
    (show Monotone fun j ↦ P j i from fun _ _ e ↦ h e i).directed_le
  simp only [coe_iInf, hi]
  exact Set.iUnion_iInter_of_monotone (s := fun i j ↦ (P j i : Set M)) fun i _ _ e ↦ h e i

/-- Preimages commute with directed unions. -/
theorem comap_iSup_of_directed {R S M N ι : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
    [Nonempty ι] {σ : R →+* S} (f : M →ₛₗ[σ] N)
    {V : ι → Submodule S N} (h : Directed (· ≤ ·) V) :
    (⨆ i, V i).comap f = ⨆ i, (V i).comap f := by
  ext x
  have hd : Directed (· ≤ ·) fun i ↦ (V i).comap f :=
    h.mono_comp (· ≤ ·) (g := comap f) (fun _ _ h ↦ comap_mono h)
  simp only [mem_iSup_of_directed _ hd, mem_comap, mem_iSup_of_directed _ h]

end Submodule
