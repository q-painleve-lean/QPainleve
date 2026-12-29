/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact inclusion of an induced heart

When a triangulated subcategory inherits a t-structure, its heart is the full
subcategory of the ambient heart on the objects lying in it. The inclusion
is exact. In particular any family detecting exact sequences on the ambient
heart can be used without choosing new models of kernels and cokernels.
-/

public section

open CategoryTheory Limits Triangulated

namespace CategoryTheory.ObjectProperty

variable {C H : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category* H] [Preadditive H] (P : ObjectProperty C) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms] (t : TStructure C) [P.HasInducedTStructure t]
  [t.Heart H] (R : ObjectProperty H) (hR : ∀ A : H, P (t.ιHeart.obj A) ↔ R A)

include hR

/-- A short exact sequence in an induced heart remains short exact in the
ambient heart. This only uses the distinguished triangles representing the
short exact sequences. -/
theorem shortExact_map_ι_of_tStructureHeart [IsTriangulated C]
    {S : ShortComplex R.FullSubcategory} (hS : S.ShortExact) :
    (S.map R.ι).ShortExact := by
  let := P.tStructureHeart t R hR
  obtain ⟨δ, hδ⟩ := (P.tStructure t).exists_distTriang_of_shortExact hS
  exact (t.shortExact_iff_exists_distTriang _).mpr ⟨_, P.ι.map_distinguished _ hδ⟩

/-- The embedding of the induced heart preserves kernels, cokernels and
all other finite limits and colimits. -/
theorem exact_ι_of_tStructureHeart [IsTriangulated C] :
    PreservesFiniteLimits R.ι ∧ PreservesFiniteColimits R.ι := by
  let := P.tStructureHeart t R hR
  let := t.heartAbelian H
  let := (P.tStructure t).heartAbelian R.FullSubcategory
  exact (R.ι.exact_tfae.out 1 4).mp fun _ hS ↦
    P.shortExact_map_ι_of_tStructureHeart t R hR hS

end CategoryTheory.ObjectProperty
