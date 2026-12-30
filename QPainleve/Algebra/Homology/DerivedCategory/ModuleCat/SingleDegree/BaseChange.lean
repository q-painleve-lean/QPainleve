/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Single.Comparison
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
open TauCeti.CommAlgCat (finiteProjectiveOfRank_prop_iff)

local notation "D" => ObjectProperty.FullSubcategory (singleDegreeProperty R j r)
local notation "H" => homologyFunctor (ModuleCat R) j
local notation "H'" => homologyFunctor (ModuleCat S) j
local notation "Σ'" => singleFunctor (ModuleCat S) j

section Flat

variable (K : DerivedCategory (ModuleCat.{u} R)) [K.IsGE j] [K.IsLE j]
    [Module.Flat R ((homologyFunctor (ModuleCat.{u} R) j).obj K)]

/-- An object concentrated in degree `j` with flat homology stays concentrated
in that degree after an arbitrary derived change of rings. -/
def flatSingleBaseChangeIso :
    (derivedExtendScalars f).obj K ≅
      (Σ').obj ((ModuleCat.extendScalars f).obj ((H).obj K)) :=
  singleFunctorComparisonIso (f.derivedExtendScalarsSingleHom j) K

@[simp] theorem flatSingleBaseChangeIso_hom :
    (flatSingleBaseChangeIso f j K).hom =
      (derivedExtendScalars f).map (isoSingleFunctorHomology K j).hom ≫
        (f.derivedExtendScalarsSingleHom j).app ((H).obj K) :=
  singleFunctorComparisonIso_hom _ _

@[simp] theorem flatSingleBaseChangeIso_inv :
    (flatSingleBaseChangeIso f j K).inv =
      inv ((f.derivedExtendScalarsSingleHom j).app ((H).obj K)) ≫
        (derivedExtendScalars f).map (isoSingleFunctorHomology K j).inv :=
  singleFunctorComparisonIso_inv _ _

/-- Identify the homology after derived base change with ordinary extension of
scalars when the only homology module is flat. -/
@[expose, simps! hom inv]
def flatHomologyBaseChangeIso :
    (H').obj ((derivedExtendScalars f).obj K) ≅
      (ModuleCat.extendScalars f).obj ((H).obj K) :=
  (H').mapIso (flatSingleBaseChangeIso f j K) ≪≫
    (singleFunctorCompHomologyFunctorIso _ j).app _

variable {K} {L : DerivedCategory (ModuleCat.{u} R)} [L.IsGE j] [L.IsLE j]
    [Module.Flat R ((homologyFunctor (ModuleCat.{u} R) j).obj L)]

@[reassoc]
theorem flatSingleBaseChangeIso_hom_naturality (a : K ⟶ L) :
    (derivedExtendScalars f).map a ≫ (flatSingleBaseChangeIso f j L).hom =
      (flatSingleBaseChangeIso f j K).hom ≫
        (Σ').map ((ModuleCat.extendScalars f).map ((H).map a)) :=
  singleFunctorComparisonIso_hom_naturality (f.derivedExtendScalarsSingleHom j) a

@[reassoc]
theorem flatHomologyBaseChangeIso_hom_naturality (a : K ⟶ L) :
    (H').map ((derivedExtendScalars f).map a) ≫ (flatHomologyBaseChangeIso f j L).hom =
      (flatHomologyBaseChangeIso f j K).hom ≫ (ModuleCat.extendScalars f).map ((H).map a) := by
  dsimp only [flatHomologyBaseChangeIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    Iso.app_hom]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, flatSingleBaseChangeIso_hom_naturality,
    CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((singleFunctorCompHomologyFunctorIso _ j).hom.naturality
    ((ModuleCat.extendScalars f).map ((H).map a)))

end Flat

instance (K : D) : Module.Projective R ((H).obj K.obj) :=
  (finiteProjectiveOfRank_prop_iff.mp ((fixedRankHomology R j r).obj K).property).1.2

instance (K : D) : Module.Finite R ((H).obj K.obj) :=
  (finiteProjectiveOfRank_prop_iff.mp ((fixedRankHomology R j r).obj K).property).1.1

/-- Apply the flat comparison to the entire fixed-rank subcategory. -/
def fixedRankSingleBaseChangeIso :
    (singleDegreeProperty R j r).ι ⋙ derivedExtendScalars f ≅
      (singleDegreeProperty R j r).ι ⋙ H ⋙ ModuleCat.extendScalars f ⋙ Σ' :=
  NatIso.ofComponents (fun K ↦ flatSingleBaseChangeIso f j K.obj)
    fun {_ _} a ↦ flatSingleBaseChangeIso_hom_naturality f j a.hom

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
  NatIso.ofComponents (fun K ↦ flatHomologyBaseChangeIso f j K.obj)
    fun {_ _} a ↦ flatHomologyBaseChangeIso_hom_naturality f j a.hom

@[simp] theorem fixedRankHomologyBaseChangeIso_hom_app (K : D) :
    (fixedRankHomologyBaseChangeIso f j r).hom.app K =
      (H').map ((derivedExtendScalars f).map (isoSingleFunctorHomology K.obj j).hom ≫
        (f.derivedExtendScalarsSingleHom j).app ((H).obj K.obj)) ≫
        (singleFunctorCompHomologyFunctorIso _ j).hom.app
          ((ModuleCat.extendScalars f).obj ((H).obj K.obj)) := by
  simp [fixedRankHomologyBaseChangeIso, flatHomologyBaseChangeIso, flatSingleBaseChangeIso]

@[simp] theorem fixedRankHomologyBaseChangeIso_inv_app (K : D) :
    (fixedRankHomologyBaseChangeIso f j r).inv.app K =
      (singleFunctorCompHomologyFunctorIso _ j).inv.app
          ((ModuleCat.extendScalars f).obj ((H).obj K.obj)) ≫
        (H').map (inv ((f.derivedExtendScalarsSingleHom j).app ((H).obj K.obj)) ≫
          (derivedExtendScalars f).map (isoSingleFunctorHomology K.obj j).inv) := by
  simp [fixedRankHomologyBaseChangeIso, flatHomologyBaseChangeIso, flatSingleBaseChangeIso]

end DerivedCategory
