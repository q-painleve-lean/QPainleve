/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Computing a cohomology object after a triangulated functor

A functor preserving cohomology vanishing on a class of complexes
need not be t-exact on the whole derived category. Apply it to the
two truncation triangles cutting out a single graded piece.
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory DerivedCategory.TStructure

universe v v'

namespace DerivedCategory.HomologySequence

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{v'} D]
    (T : Pretriangulated.Triangle (DerivedCategory D))
    (hT : T ∈ distTriang _) (n : ℤ)

include hT

/-- The first arrow induces an isomorphism if the neighboring groups of the cone vanish. -/
theorem isIso_homologyMap_mor₁_of_isZero
    (h₁ : IsZero ((homologyFunctor D (n - 1)).obj T.obj₃))
    (h₀ : IsZero ((homologyFunctor D n).obj T.obj₃)) :
    IsIso ((homologyFunctor D n).map T.mor₁) := by
  have : Mono ((homologyFunctor D n).map T.mor₁) :=
    (mono_homologyMap_mor₁_iff _ hT (n - 1) n).2 (h₁.eq_of_src _ _)
  have : Epi ((homologyFunctor D n).map T.mor₁) :=
    (epi_homologyMap_mor₁_iff _ hT n).2 (h₀.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The second arrow induces an isomorphism if the neighboring groups of the fiber vanish. -/
theorem isIso_homologyMap_mor₂_of_isZero
    (h₀ : IsZero ((homologyFunctor D n).obj T.obj₁))
    (h₁ : IsZero ((homologyFunctor D (n + 1)).obj T.obj₁)) :
    IsIso ((homologyFunctor D n).map T.mor₂) := by
  have : Mono ((homologyFunctor D n).map T.mor₂) :=
    (mono_homologyMap_mor₂_iff _ hT n).2 (h₀.eq_of_src _ _)
  have : Epi ((homologyFunctor D n).map T.mor₂) :=
    (epi_homologyMap_mor₂_iff _ hT n (n + 1)).2 (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end DerivedCategory.HomologySequence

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
  have hi : IsIso ((homologyFunctor D n).map (F.map ((t.truncLTι (n + 1)).app K))) :=
    HomologySequence.isIso_homologyMap_mor₁_of_isZero _
      (F.map_distinguished _ (t.triangleLTGE_distinguished (n + 1) K)) n
      ((isGE_iff _ _).mp h₁ (n - 1) (by lia)) ((isGE_iff _ _).mp h₁ n (by lia))
  have hj : IsIso ((homologyFunctor D n).map (F.map ((t.truncGEπ n).app L))) :=
    HomologySequence.isIso_homologyMap_mor₂_of_isZero _
      (F.map_distinguished _ (t.triangleLTGE_distinguished n L)) n
      ((isLE_iff _ _).mp h₂ n (by lia)) ((isLE_iff _ _).mp h₂ (n + 1) (by lia))
  exact ⟨(asIso ((homologyFunctor D n).map (F.map ((t.truncLTι (n + 1)).app K)))).symm ≪≫
    asIso ((homologyFunctor D n).map (F.map ((t.truncGEπ n).app L))) ≪≫
    (homologyFunctor D n).mapIso (F.mapIso (truncGETruncLTIsoSingleFunctor K n))⟩

end CategoryTheory.Functor
