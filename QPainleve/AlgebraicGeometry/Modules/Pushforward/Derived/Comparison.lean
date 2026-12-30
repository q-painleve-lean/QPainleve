/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Truncation
import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Single.Degree
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure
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

/-- It suffices to preserve upper cohomological bounds on the subcategory
supported on the original cohomology support. -/
theorem nonempty_homology_totalDirectImage_iso_of_support_bounds
    {K : DerivedCategory X.Modules} (hK : DQCoh X K)
    (h : ∀ L, DQCoh X L → cohomologySupport L ⊆ cohomologySupport K →
      ∀ i, L.IsLE i → (f.totalDirectImage.obj L).IsLE i)
    (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K) ≅
      (pushforward f).obj ((homologyFunctor X.Modules n).obj K)) := by
  have hq : homologyIn (isQuasicoherent X) K := (homologyIn_iff _).mpr (DQCoh.mem_iff.mp hK)
  have hl := homologyIn_truncLE_obj hq n
  let L := (t.truncLT (n + 1)).obj K
  have hlo := t.isLE_truncLT_obj L n (n - 1)
  have he : DQCoh X ((t.truncLT n).obj L) := by
    simpa only [DQCoh.mem_iff, homologyIn_iff, Triangulated.TStructure.truncLE,
      sub_add_cancel] using
      homologyIn_truncLE_obj hl (n - 1)
  obtain ⟨d⟩ := f.totalDirectImage.nonempty_homology_obj_iso_homology_singleFunctor_of_bounds K n
    (by infer_instance)
    (h _ he ((L.cohomologySupport_truncLT_subset _).trans
      (K.cohomologySupport_truncLT_subset _)) (n - 1) hlo)
  let e := ((pushforward f).rightDerivedFunctorSingleSelfIso n).app
    ((homologyFunctor X.Modules n).obj K)
  exact ⟨d ≪≫ e⟩

end AlgebraicGeometry.Scheme.Hom
