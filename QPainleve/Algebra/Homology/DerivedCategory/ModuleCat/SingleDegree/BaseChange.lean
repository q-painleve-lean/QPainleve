/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence

/-! # Base change of the recovered projective module -/

public noncomputable section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace DerivedCategory

variable {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
    (f : R →+* S) (j : ℤ) (r : ℕ)

open CategoryTheory.Functor
open ModuleCat (projectivesOfRank projectivesOfRank_iff)

local notation "D" => ObjectProperty.FullSubcategory (singleDegreeProperty R j r)
local notation "H" => homologyFunctor (ModuleCat R) j
local notation "H'" => homologyFunctor (ModuleCat S) j
local notation "Σ'" => singleFunctor (ModuleCat S) j

instance (K : D) : Module.Projective R ((H).obj K.obj) :=
  ((projectivesOfRank_iff _ r).mp
    (((singleDegreeProperty_iff_homology R j r _).mp K.property).2)).2.1

instance (K : D) : Module.Finite R ((H).obj K.obj) :=
  ((projectivesOfRank_iff _ r).mp
    (((singleDegreeProperty_iff_homology R j r _).mp K.property).2)).1

/-- After arbitrary derived base change a single-degree object is the
ordinary scalar extension of its homology, placed in the same degree. -/
def fixedRankSingleBaseChangeIso :
    (singleDegreeProperty R j r).ι ⋙ derivedExtendScalars f ≅
      (singleDegreeProperty R j r).ι ⋙ H ⋙ ModuleCat.extendScalars f ⋙ Σ' :=
  NatIso.ofComponents (fun K ↦ (derivedExtendScalars f).mapIso
      (isoSingleFunctorHomology K.obj j) ≪≫ f.derivedExtendScalarsSingleIso ((H).obj K.obj) j)
    (by
      intro K L a
      dsimp only [Iso.trans_hom, CategoryTheory.Functor.comp_map, ObjectProperty.ι_map,
        ObjectProperty.ι_obj, CategoryTheory.Functor.mapIso_hom]
      erw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
        isoSingleFunctorHomology_hom_naturality (q := j) a.hom, CategoryTheory.Functor.map_comp,
        Category.assoc, Category.assoc, RingHom.derivedExtendScalarsSingleIso_hom,
        RingHom.derivedExtendScalarsSingleIso_hom]
      exact congrArg (_ ≫ ·) ((f.derivedExtendScalarsSingleHom j).naturality ((H).map a.hom)))

@[simp] theorem fixedRankSingleBaseChangeIso_hom_app (K : D) :
    (fixedRankSingleBaseChangeIso f j r).hom.app K =
      (derivedExtendScalars f).map (isoSingleFunctorHomology K.obj j).hom ≫
        (f.derivedExtendScalarsSingleHom j).app ((H).obj K.obj) := by
  simp [fixedRankSingleBaseChangeIso]

@[simp] theorem fixedRankSingleBaseChangeIso_inv_app (K : D) :
    (fixedRankSingleBaseChangeIso f j r).inv.app K =
      inv ((f.derivedExtendScalarsSingleHom j).app ((H).obj K.obj)) ≫
        (derivedExtendScalars f).map (isoSingleFunctorHomology K.obj j).inv := by
  simp [fixedRankSingleBaseChangeIso]

/-- Homology commutes naturally with every base change on the rank locus. -/
def fixedRankHomologyBaseChangeIso :
    (singleDegreeProperty R j r).ι ⋙ derivedExtendScalars f ⋙ H' ≅
      (singleDegreeProperty R j r).ι ⋙ H ⋙ ModuleCat.extendScalars f :=
  (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (fixedRankSingleBaseChangeIso f j r) H' ≪≫
    CategoryTheory.Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (CategoryTheory.Functor.associator _ _ _ ≪≫
      isoWhiskerLeft _ (CategoryTheory.Functor.associator _ _ _ ≪≫
        isoWhiskerLeft _ (singleFunctorCompHomologyFunctorIso _ j) ≪≫
        CategoryTheory.Functor.rightUnitor _))

@[simp] theorem fixedRankHomologyBaseChangeIso_hom_app (K : D) :
    (fixedRankHomologyBaseChangeIso f j r).hom.app K =
      (H').map ((derivedExtendScalars f).map (isoSingleFunctorHomology K.obj j).hom ≫
        (f.derivedExtendScalarsSingleHom j).app ((H).obj K.obj)) ≫
        (singleFunctorCompHomologyFunctorIso _ j).hom.app
          ((ModuleCat.extendScalars f).obj ((H).obj K.obj)) := by
  simp [fixedRankHomologyBaseChangeIso]

@[simp] theorem fixedRankHomologyBaseChangeIso_inv_app (K : D) :
    (fixedRankHomologyBaseChangeIso f j r).inv.app K =
      (singleFunctorCompHomologyFunctorIso _ j).inv.app
          ((ModuleCat.extendScalars f).obj ((H).obj K.obj)) ≫
        (H').map (inv ((f.derivedExtendScalarsSingleHom j).app ((H).obj K.obj)) ≫
          (derivedExtendScalars f).map (isoSingleFunctorHomology K.obj j).inv) := by
  simp [fixedRankHomologyBaseChangeIso]

end DerivedCategory
