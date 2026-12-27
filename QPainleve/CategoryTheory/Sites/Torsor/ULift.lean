/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.ULift

/-!
# Changing the universe of torsors

Lifting the sections of a torsor is an equivalence even on a large site. This
allows extension of the structure group in the universe of the site followed
by descent to a group sheaf with small sections.
-/

public noncomputable section

universe w' w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (G : Sheaf J GrpCat.{w})

/-- Lift sections of torsors and their morphisms. -/
def uliftFunctor :
    Torsor G ⥤ Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G) where
  obj P := P.ulift
  map f := uliftMap f
  map_id _ := uliftMap_id _
  map_comp _ _ := uliftMap_comp _ _

@[simp] theorem uliftFunctor_obj (P : Torsor G) :
    (uliftFunctor.{w'} G).obj P = P.ulift.{w'} := (rfl)

/-- The comparison with the lifted torsor, without unfolding the functor. -/
def uliftFunctorObjIso (P : Torsor G) : (uliftFunctor.{w'} G).obj P ≅ P.ulift.{w'} :=
  eqToIso (uliftFunctor_obj G P)

/-- Under the object comparison the functor acts by lifting the given torsor map. -/
@[reassoc (attr := simp)] theorem uliftFunctor_map {P Q : Torsor G} (f : P ⟶ Q) :
    (uliftFunctor.{w'} G).map f ≫ (uliftFunctorObjIso G Q).hom =
      (uliftFunctorObjIso G P).hom ≫ uliftMap.{w'} f := by
  change uliftMap.{w'} f ≫ 𝟙 _ = 𝟙 _ ≫ uliftMap.{w'} f
  rw [Category.comp_id, Category.id_comp]

instance : (uliftFunctor.{w'} G).Faithful where
  map_injective {P Q} f g h := by
    ext U p
    have e := congrArg (fun a ↦ a.hom.hom.app U (P.uliftSectionsEquiv.{w'} U (ULift.up p)))
      (show uliftMap.{w'} f = uliftMap.{w'} g from h)
    simpa using e

instance : (uliftFunctor.{w'} G).Full where
  map_surjective {P Q} f := by
    change P.ulift.{w'} ⟶ Q.ulift.{w'} at f
    refine ⟨(isoOfUliftIso (asIso f)).hom, ?_⟩
    change uliftMap.{w'} _ = f
    ext U p
    obtain ⟨⟨p⟩, rfl⟩ := (P.uliftSectionsEquiv U).surjective p
    simp only [TypeCat.Fun.toFun_apply, uliftMap_hom_app_uliftSectionsEquiv,
      isoOfUliftIso_hom_app, asIso_hom]
    exact (Q.uliftSectionsEquiv.{w'} U).apply_symm_apply _

instance : (uliftFunctor.{w'} G).EssSurj where
  mem_essImage P := exists_iso_ulift P

instance : (uliftFunctor.{w'} G).IsEquivalence where

/-- The universe of torsor sections can be changed without losing any objects or arrows. -/
@[expose] def uliftEquivalence :
    Torsor G ≌ Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G) :=
  (uliftFunctor.{w'} G).asEquivalence

@[simp] theorem uliftEquivalence_functor :
    (uliftEquivalence.{w'} G).functor = uliftFunctor.{w'} G := rfl

end CategoryTheory.Sheaf.Torsor
