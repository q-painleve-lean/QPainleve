/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.CategoryTheory.Triangulated.TStructure.TExact
import QPainleve.Algebra.Homology.DerivedCategory.Homology.Bottom
import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic

/-! # Top cohomology for a derived left adjoint to an exact functor -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w u' v' w'

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    {F : C ⥤ D} {G : D ⥤ C} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {L : DerivedCategory C ⥤ DerivedCategory D}
    (a : F ⊣ G) (d : L ⊣ G.mapDerivedCategory) (n : ℤ)

/-- Comparison from applying the ordinary left adjoint to cohomology
to taking cohomology of the derived left adjoint. -/
def homologyComparison :
    homologyFunctor C n ⋙ F ⟶ L ⋙ homologyFunctor D n :=
  (mateEquiv d a).symm (G.mapDerivedCategoryCompHomologyFunctorIso n).hom

/-- The comparison intertwines the ordinary and derived adjunction units. -/
@[reassoc]
theorem unit_app_comp_map_homologyComparison_app (X : DerivedCategory C) :
    (homologyFunctor C n).map (d.unit.app X) ≫
        (G.mapDerivedCategoryCompHomologyFunctorIso n).hom.app (L.obj X) =
      a.unit.app ((homologyFunctor C n).obj X) ≫ G.map ((a.homologyComparison d n).app X) :=
  unit_mateEquiv_symm d a (G.mapDerivedCategoryCompHomologyFunctorIso n).hom X

/-- At the upper bound of a complex the comparison is an isomorphism.
No projective resolution of the complex is required. -/
theorem isIso_homologyComparison_app (X : DerivedCategory C) [X.IsLE n] :
    IsIso ((a.homologyComparison d n).app X) := by
  have hL : (L.obj X).IsLE n :=
    (d.forall_isLE_obj_iff_forall_isGE_obj TStructure.t TStructure.t
      (rfl : n + 1 = _) (rfl : n + 1 = _)).2
      (fun Y _ ↦ G.mapDerivedCategory.isGE_obj TStructure.t TStructure.t Y (n + 1)) X inferInstance
  apply isIso_of_coyoneda_map_bijective
  intro B
  let Y := (singleFunctor D n).obj B
  have hY : (G.mapDerivedCategory.obj Y).IsGE n :=
    G.mapDerivedCategory.isGE_obj TStructure.t TStructure.t Y n
  let e := (singleFunctorCompHomologyFunctorIso D n).app B
  let i := G.mapDerivedCategoryCompHomologyFunctorIso n
  have h := homologyFunctor_map_bijective_of_isLE_of_isGE (L.obj X) Y n
  have k := homologyFunctor_map_bijective_of_isLE_of_isGE X (G.mapDerivedCategory.obj Y) n
  rw [← Function.Bijective.of_comp_iff _ (e.homToEquiv.bijective.comp h),
    ← Function.Bijective.of_comp_iff' (a.homEquiv _ B).bijective]
  convert! (((i.app Y ≪≫ G.mapIso e).homToEquiv.bijective.comp k).comp
    (d.homEquiv X Y).bijective) using 1
  funext f
  have hu : a.homEquiv _ _ ((a.homologyComparison d n).app X) =
      (homologyFunctor C n).map (d.unit.app X) ≫ i.hom.app (L.obj X) :=
    (a.homEquiv_unit _ _ _).trans (a.unit_app_comp_map_homologyComparison_app d n X).symm
  simp only [Function.comp_apply, Iso.homToEquiv_apply, homEquiv_naturality_right,
    hu, d.homEquiv_unit, Functor.map_comp, Category.assoc, Iso.trans_hom, Functor.mapIso_hom]
  exact congrArg ((homologyFunctor C n).map (d.unit.app X) ≫ ·)
    (i.hom.naturality_assoc f (G.map e.hom)).symm

/-- If the ordinary unit is epic on top cohomology, so is the derived unit
in that degree. -/
theorem epi_homologyFunctor_map_unit_app (X : DerivedCategory C) [X.IsLE n]
    [Epi (a.unit.app ((homologyFunctor C n).obj X))] :
    Epi ((homologyFunctor C n).map (d.unit.app X)) := by
  let e := (G.mapDerivedCategoryCompHomologyFunctorIso n).hom.app (L.obj X)
  have he := a.unit_app_comp_map_homologyComparison_app d n X
  have := a.isIso_homologyComparison_app d n X
  have : Epi ((homologyFunctor C n).map (d.unit.app X) ≫ e) := by
    rw [he]
    infer_instance
  exact (epi_comp_iff_of_isIso _ e).mp this

include d in
/-- Under the same epimorphism condition, maps out of a projective
placed in the top degree lift through the derived left adjoint. -/
theorem surjective_map_singleFunctor_of_epi_unit (X : DerivedCategory C) [X.IsLE n]
    [Epi (a.unit.app ((homologyFunctor C n).obj X))] (P : C) [Projective P] :
    Function.Surjective (L.map : ((singleFunctor C n).obj P ⟶ X) → _) := by
  intro f
  let A := (singleFunctor C n).obj P
  let u := d.unit.app X
  let H := homologyFunctor C n
  let v := (d.homEquiv A (L.obj X)) f
  have : Epi (H.map u) := a.epi_homologyFunctor_map_unit_app d n X
  have : Projective (H.obj A) :=
    Projective.of_iso ((singleFunctorCompHomologyFunctorIso C n).app P).symm inferInstance
  obtain ⟨g, hg⟩ := (homologyFunctor_map_bijective_of_projective P X n).surjective
    (Projective.factorThru (H.map v) (H.map u))
  refine ⟨g, (d.homEquiv _ _).injective ?_⟩
  rw [← Category.comp_id (L.map g), d.homEquiv_naturality_left, d.homEquiv_id]
  apply (homologyFunctor_map_bijective_of_projective P _ n).injective
  change H.map (g ≫ u) = H.map v
  rw [H.map_comp, show H.map g = _ from hg, Projective.factorThru_comp]

end CategoryTheory.Adjunction
