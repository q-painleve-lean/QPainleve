/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.LineRepresentation.BaseChange
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.LineRepresentation.Criterion
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Pushout

/-!
# Geometric reconstruction after arbitrary change of base

For an algebra flat over the base, the derived pullback along the change
of coefficient algebras really does compute the change of line representation.
The geometric test only involves points of the new base. In particular,
a complex can pass the test there without being a line over the old base.
-/

public noncomputable section

open CategoryTheory TauCeti ModuleCat
open TauCeti.DerivedDeRham

universe u w w' w₁ w₂

namespace DerivedCategory

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} S)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
  (j : ℤ)

local notation "F" => ModuleCat.restrictScalars (algebraMap R A)
local notation "I" => ObjectProperty.ι (lineRepresentationProperty R A j)
local notation "I'" => ObjectProperty.ι (lineRepresentationProperty S B j)
local notation "H" => homologyFunctor (ModuleCat A) j
local notation "J" => singleFunctor (ModuleCat B) j
local notation "E" => lineRepresentationEquiv R A j

local notation "V" => lineRepresentationBaseChange R A S B j

local notation "T" => derivedExtendScalars (algebraMap A B)
local notation "Σ" => singleFunctor (ModuleCat A) j

variable [Module.Flat R A]

/-- Geometric reconstruction after an arbitrary affine change of base,
assuming only perfection on the original base and flatness of its algebra. -/
theorem existsUnique_character_derivedExtendScalars_iff_geometric
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsPerfect R ((F).mapDerivedCategory.obj K)) :
    (∃! χ : B →ₐ[S] S, ∃ L : ModuleCat.{u} S, Module.Invertible S L ∧
      Nonempty ((T).obj K ≅ (J).obj ((restrictScalars χ.toRingHom).obj L))) ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (g : S →+* k) (i : ℤ),
        ((F).mapDerivedCategory.obj K).fieldHomologyRank (g.comp (algebraMap R S)) i =
          if i = j then 1 else 0 := by
  refine (singleDegreeProperty_one_restrictScalars_iff_existsUnique S ((T).obj K) j).symm.trans ?_
  refine ((singleDegreeProperty S j 1).prop_iff_of_iso
    ((derivedRestrictExtendPushoutIso R A S B).app K)).symm.trans ?_
  rw [singleDegreeProperty_iff]
  simpa only [Nat.cast_one, Functor.comp_obj] using
    ((F).mapDerivedCategory.obj K).exists_single_projective_iff_geometric (algebraMap R S) hK j 1

local notation "ι" => Core.inclusion _

/-- The groupoid pullback agrees naturally with derived extension along
the map of algebras whenever the original algebra is flat over the base. -/
def lineRepresentationBaseChangeDerivedIso :
    I ⋙ ι ⋙ T ≅ V ⋙ I' ⋙ ι := by
  let e : I ≅ I ⋙ (H).core ⋙ (Σ).core :=
    Functor.isoWhiskerRight (E).counitIso.symm I ≪≫
      Functor.isoWhiskerLeft (E).inverse (lineRepresentationEquivFunctorIso R A j) ≪≫
      Functor.isoWhiskerRight (lineRepresentationEquivHomologyIso R A j) (Σ).core
  let a := Functor.whiskerLeft (I ⋙ ι ⋙ H) ((algebraMap A B).derivedExtendScalarsSingleHom j)
  haveI : IsIso a := (NatTrans.isIso_iff_isIso_app _).mpr fun K ↦
    have := invertible_restrictScalars_homology_of_lineRepresentationProperty R A j K
    isIso_derivedExtendScalarsSingleHom_of_flat R A S B j ((H).obj K.obj.of)
  exact Functor.isoWhiskerRight e (ι ⋙ T) ≪≫ asIso a ≪≫
    Functor.isoWhiskerRight ((lineRepresentationProperty S B j).liftCompιIso
      (I ⋙ (H).core ⋙ (extendScalars (algebraMap A B)).core ⋙ (J).core)
      (fun K ↦ ((V).obj K).property)).symm ι

local notation "D" => ObjectProperty.FullSubcategory (lineRepresentationProperty R A j)

@[simp] theorem lineRepresentationBaseChangeDerivedIso_hom_app (K : D) :
    (lineRepresentationBaseChangeDerivedIso R A S B j).hom.app K =
      (T).map (((E).counitIso.inv.app K).hom ≫
        (lineRepresentationEquivFunctorIso R A j).hom.app ((E).inverse.obj K) ≫
        (Σ).core.map ((lineRepresentationEquivHomologyIso R A j).hom.app K)).iso.hom ≫
      ((algebraMap A B).derivedExtendScalarsSingleHom j).app ((H).obj K.obj.of) ≫
      (eqToHom (lineRepresentationBaseChange_obj_obj R A S B j K).symm).iso.hom := by rfl

@[simp] theorem lineRepresentationBaseChangeDerivedIso_inv_app (K : D) :
    let _ := invertible_restrictScalars_homology_of_lineRepresentationProperty R A j K
    let _ := isIso_derivedExtendScalarsSingleHom_of_flat R A S B j ((H).obj K.obj.of)
    (lineRepresentationBaseChangeDerivedIso R A S B j).inv.app K =
      (eqToHom (lineRepresentationBaseChange_obj_obj R A S B j K)).iso.hom ≫
      inv (((algebraMap A B).derivedExtendScalarsSingleHom j).app ((H).obj K.obj.of)) ≫
      (T).map (((E).counitIso.inv.app K).hom ≫
        (lineRepresentationEquivFunctorIso R A j).hom.app ((E).inverse.obj K) ≫
        (Σ).core.map ((lineRepresentationEquivHomologyIso R A j).hom.app K)).iso.inv := by
  intro h h'
  apply (cancel_mono ((lineRepresentationBaseChangeDerivedIso R A S B j).hom.app K)).mp
  rw [Iso.inv_hom_id_app, lineRepresentationBaseChangeDerivedIso_hom_app]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, IsIso.inv_hom_id_assoc]
  exact ((Core.inclusion _).mapIso
    (eqToIso (lineRepresentationBaseChange_obj_obj R A S B j K))).hom_inv_id.symm

include S in
/-- Under derived extension the scheme-theoretic support of the surviving
module is given by the extended annihilator ideal. -/
theorem annihilator_homology_derivedExtendScalars_of_lineRepresentation (K : D) :
    Module.annihilator B ((homologyFunctor (ModuleCat B) j).obj ((T).obj K.obj.of)) =
      (Module.annihilator A ((H).obj K.obj.of)).map (algebraMap A B) := by
  let e := (homologyFunctor (ModuleCat B) j).mapIso
    ((lineRepresentationBaseChangeDerivedIso R A S B j).app K)
  exact e.toLinearEquiv.annihilator_eq.trans (lineRepresentationBaseChange_annihilator R A S B j K)

end DerivedCategory
