/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Vanishing
import QPainleve.Algebra.Homology.DerivedCategory.Homology.Truncation

/-! # Cohomology of an affine direct image over an arbitrary scheme -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

open DerivedCategory.TStructure

/-- An affine morphism computes derived direct image on cohomology sheaves.
No boundedness or global termwise quasi-coherent model is required. -/
theorem nonempty_homology_totalDirectImage_iso [IsAffineHom f]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K) ≅
      (pushforward f).obj ((homologyFunctor X.Modules n).obj K)) := by
  have : ((homologyFunctor X.Modules n).obj K).IsQuasicoherent := DQCoh.mem_iff.mp hK n
  obtain ⟨e⟩ := f.nonempty_homology_totalDirectImage_singleFunctor_iso
    ((homologyFunctor X.Modules n).obj K) n
  obtain ⟨hl, hu⟩ := (DQCoh X).mem_of_hasInducedTStructure t _
    (t.triangleLTGE_distinguished (n + 1) K) n (n + 1) rfl
    (t.isLE_truncLT_obj K _ n) hK inferInstance
  let L := (t.truncLT (n + 1)).obj K
  have hlo := t.isLE_truncLT_obj L n (n - 1)
  have he := ((DQCoh X).mem_of_hasInducedTStructure t _ (t.triangleLTGE_distinguished n L)
    (n - 1) n (by lia) hlo hl inferInstance).1
  obtain ⟨d⟩ := f.totalDirectImage.nonempty_homology_obj_iso_homology_singleFunctor_of_bounds K n
    ((f.isGE_totalDirectImage_iff hu _).mpr inferInstance)
    ((f.isLE_totalDirectImage_iff he _).mpr inferInstance)
  exact ⟨d ≪≫ e⟩

end AlgebraicGeometry.Scheme.Hom
