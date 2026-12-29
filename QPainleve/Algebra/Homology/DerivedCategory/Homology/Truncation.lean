/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.CategoryTheory.Triangulated.TStructure.Amplitude.Truncation
import TauCeti.Algebra.Homology.DerivedCategory.Heart
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Computing a cohomology object after a triangulated functor

A functor preserving cohomology vanishing on a class of complexes
need not be t-exact on the whole derived category. Apply it to the
two truncation triangles cutting out a single graded piece.
-/

public section

open CategoryTheory DerivedCategory DerivedCategory.TStructure

universe v v'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{v'} D]
    (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
    (K : DerivedCategory C) (n : ℤ)

/-- Compare with a single cohomology object given bounds on just the
two discarded pieces, without requiring global t-exactness of `F`. -/
theorem nonempty_homology_obj_iso_homology_singleFunctor_of_bounds
    (h₁ : (F.obj ((t.truncGE (n + 1)).obj K)).IsGE (n + 1))
    (h₂ : (F.obj ((t.truncLT n).obj ((t.truncLT (n + 1)).obj K))).IsLE (n - 1)) :
    Nonempty ((homologyFunctor D n).obj (F.obj K) ≅ (homologyFunctor D n).obj
      (F.obj ((singleFunctor C n).obj ((homologyFunctor C n).obj K)))) := by
  let L := (t.truncLT (n + 1)).obj K
  have hi : IsIso ((homologyFunctor D n).map (F.map ((t.truncLTι (n + 1)).app K))) := by
    have := t.isIso_homologyZero_shift_map_map_truncLTι t F K (n + 1) n h₁
    rw [← NatIso.isIso_map_iff (homologyZeroShiftCompHeartEquivalenceInverseIso n),
      Functor.comp_map]
    infer_instance
  have hj : IsIso ((homologyFunctor D n).map (F.map ((t.truncGEπ n).app L))) := by
    have := t.isIso_homologyZero_shift_map_map_truncGEπ t F L n n h₂
    rw [← NatIso.isIso_map_iff (homologyZeroShiftCompHeartEquivalenceInverseIso n),
      Functor.comp_map]
    infer_instance
  exact ⟨(asIso ((homologyFunctor D n).map (F.map ((t.truncLTι (n + 1)).app K)))).symm ≪≫
    asIso ((homologyFunctor D n).map (F.map ((t.truncGEπ n).app L))) ≪≫
    (homologyFunctor D n).mapIso (F.mapIso (truncGETruncLTIsoSingleFunctor K n))⟩

end CategoryTheory.Functor
