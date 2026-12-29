/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Truncation
import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.SingleDegree
import QPainleve.Algebra.Homology.DerivedCategory.Homology.Truncation

/-! # Cohomology of a direct image with bounds on a fixed support -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

open DerivedCategory.TStructure

/-- The cohomology in the original degree of a single sheaf needs
neither quasi-coherence nor affineness. -/
theorem nonempty_homology_totalDirectImage_singleFunctor_iso
    (M : X.Modules) (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj
      (f.totalDirectImage.obj ((singleFunctor X.Modules n).obj M)) ≅ (pushforward f).obj M) :=
  ⟨((pushforward f).rightDerivedFunctorSingleSelfIso n).app M⟩

/-- It suffices to preserve cohomological bounds on the subcategory
supported on the original cohomology support. -/
theorem nonempty_homology_totalDirectImage_iso_of_support_bounds
    {K : DerivedCategory X.Modules} (hK : DQCoh X K)
    (h : ∀ L, DQCoh X L → cohomologySupport L ⊆ cohomologySupport K →
      ∀ i, IsZero ((homologyFunctor X.Modules i).obj L) →
        IsZero ((homologyFunctor Y.Modules i).obj (f.totalDirectImage.obj L)))
    (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K) ≅
      (pushforward f).obj ((homologyFunctor X.Modules n).obj K)) := by
  obtain ⟨hl, hu⟩ := (DQCoh X).mem_of_hasInducedTStructure t _
    (t.triangleLTGE_distinguished (n + 1) K) n (n + 1) rfl
    (t.isLE_truncLT_obj K _ n) hK inferInstance
  let L := (t.truncLT (n + 1)).obj K
  have hlo := t.isLE_truncLT_obj L n (n - 1)
  have he := ((DQCoh X).mem_of_hasInducedTStructure t _ (t.triangleLTGE_distinguished n L)
    (n - 1) n (by lia) hlo hl inferInstance).1
  obtain ⟨d⟩ := f.totalDirectImage.nonempty_homology_obj_iso_homology_singleFunctor_of_bounds K n
    ((isGE_iff _ _).mpr fun i hi ↦ h _ hu (cohomologySupport_truncGE_subset K _) i
      (isZero_of_isGE _ (n + 1) i hi))
    ((isLE_iff _ _).mpr fun i hi ↦ h _ he
      ((cohomologySupport_truncLT_subset L _).trans (cohomologySupport_truncLT_subset K _)) i
      (isZero_of_isLE _ (n - 1) i hi))
  obtain ⟨e⟩ := f.nonempty_homology_totalDirectImage_singleFunctor_iso
    ((homologyFunctor X.Modules n).obj K) n
  exact ⟨d ≪≫ e⟩

end AlgebraicGeometry.Scheme.Hom
