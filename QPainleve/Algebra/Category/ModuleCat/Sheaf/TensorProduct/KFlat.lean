/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import QPainleve.Algebra.Category.ModuleCat.Sheaf.Skyscraper.Exact
import QPainleve.Algebra.Homology.Monoidal.KFlat.ProjectionFormula

/-! # K-flat complexes of sheaves have K-flat stalks -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace TauCeti.SheafOfModules

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X)

/-- Passage to any stalk preserves K-flatness, with no boundedness or
termwise flatness assumption. Test against the skyscraper of an acyclic complex. -/
instance isKFlat_stalkFunctor_mapHomologicalComplex_obj
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) [K.IsKFlat] :
    CochainComplex.IsKFlat (((stalkFunctor R x).mapHomologicalComplex (.up ℤ)).obj K) := by
  let L := stalkFunctor R x
  let G := skyscraperFunctor R x
  let ε : G ⋙ L ≅ 𝟭 _ := asIso (stalkSkyscraperAdjunction R x).counit
  let e : (G.prod (𝟭 _) ⋙ L.prod L) ≅ (𝟭 _).prod L :=
    NatIso.ofComponents (fun M ↦ (ε.app M.1).prod (Iso.refl _)) (by
      intro M N f
      apply Prod.ext
      · exact ε.hom.naturality f.1
      · exact (Category.comp_id _).trans (Category.id_comp _).symm)
  exact L.isKFlat_mapHomologicalComplex_obj_of_projectionFormula_of_exact G
    (Functor.isoWhiskerLeft (G.prod (𝟭 _)) (stalkFunctorTensorIso R x) ≪≫
      Functor.isoWhiskerRight e (tensor _)) K

end SheafOfModules
