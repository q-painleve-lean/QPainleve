/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.BaseChange
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.LineRepresentation.Recovery
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.BaseChange

/-!
# Base change and reconstruction of derived line representations

Change of base on the groupoid of derived line representations is computed
by extending the unique homology module and putting it back in its degree.
We compare it with extension of the recovered character and line, including
the action on isomorphisms. On restriction to the base it agrees naturally
with derived extension of scalars, even for a nonflat change of base.

The algebra need not be flat over the base, and we make no identification
with derived extension along the map of coefficient algebras.
-/

public noncomputable section

open CategoryTheory TauCeti ModuleCat
open Algebra.IsPushout

universe u w w' w₁ w₂

namespace DerivedCategory

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} S)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
  (j : ℤ)

local notation "F" => ModuleCat.restrictScalars (algebraMap R A)
local notation "G" => ModuleCat.restrictScalars (algebraMap S B)
local notation "P" => ModuleCat.extendScalars (algebraMap R S)
local notation "Q'" => ModuleCat.extendScalars (algebraMap A B)
local notation "D" => ObjectProperty.FullSubcategory (lineRepresentationProperty R A j)
local notation "D'" => ObjectProperty.FullSubcategory (lineRepresentationProperty S B j)
local notation "I" => ObjectProperty.ι (lineRepresentationProperty R A j)
local notation "I'" => ObjectProperty.ι (lineRepresentationProperty S B j)
local notation "H" => homologyFunctor (ModuleCat A) j
local notation "H'" => homologyFunctor (ModuleCat B) j
local notation "J" => singleFunctor (ModuleCat B) j
local notation "E" => lineRepresentationEquiv R A j
local notation "E'" => lineRepresentationEquiv S B j
local notation "U" => linePairBaseChange R A S B

/-- Base change on the groupoid of derived line representations in degree `j`. -/
def lineRepresentationBaseChange : D ⥤ D' :=
  (lineRepresentationProperty S B j).lift (I ⋙ (H).core ⋙ (Q').core ⋙ (J).core) fun K ↦ by
    rw [lineRepresentationProperty_iff, singleDegreeProperty_one_restrictScalars_iff]
    exact ⟨_, invertible_restrictScalars_extendScalars R A S B _
      (invertible_restrictScalars_homology_of_lineRepresentationProperty R A j K),
      ⟨Iso.refl _⟩⟩

local notation "V" => lineRepresentationBaseChange R A S B j

@[simp] theorem lineRepresentationBaseChange_obj_obj (K : D) :
    ((V).obj K).obj = (J).core.obj ((Q').core.obj ((H).core.obj K.obj)) := by rfl

@[simp] theorem lineRepresentationBaseChange_map_hom {K L : D} (a : K ⟶ L) :
    ((V).map a).hom = eqToHom (lineRepresentationBaseChange_obj_obj R A S B j K) ≫
      (J).core.map ((Q').core.map ((H).core.map a.hom)) ≫
        eqToHom (lineRepresentationBaseChange_obj_obj R A S B j L).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Forgetting the line property identifies base change with extending
the surviving homology module and placing it back in degree `j`. -/
def lineRepresentationBaseChangeιIso :
    V ⋙ I' ≅ I ⋙ (H).core ⋙ (Q').core ⋙ (J).core :=
  (lineRepresentationProperty S B j).liftCompιIso
    (I ⋙ (H).core ⋙ (Q').core ⋙ (J).core) (fun K ↦ ((V).obj K).property)

@[simp] theorem lineRepresentationBaseChangeιIso_hom_app (K : D) :
    (lineRepresentationBaseChangeιIso R A S B j).hom.app K =
      eqToHom (lineRepresentationBaseChange_obj_obj R A S B j K) := by rfl

@[simp] theorem lineRepresentationBaseChangeιIso_inv_app (K : D) :
    (lineRepresentationBaseChangeιIso R A S B j).inv.app K =
      eqToHom (lineRepresentationBaseChange_obj_obj R A S B j K).symm := by rfl

/-- Homology of the changed representation is the extension of homology,
naturally in the derived representation. -/
def lineRepresentationBaseChangeHomologyIso :
    V ⋙ I' ⋙ (H').core ≅ I ⋙ (H).core ⋙ (Q').core :=
  Functor.isoWhiskerLeft (I ⋙ (H).core ⋙ (Q').core) (singleFunctorCompHomologyFunctorIso _ j).core

private def inverseComparison :
    V ⋙ (E').inverse ⋙ lineRepresentation S B ≅ (E).inverse ⋙ U ⋙ lineRepresentation S B :=
  Functor.isoWhiskerLeft V (lineRepresentationEquivHomologyIso S B j) ≪≫
      lineRepresentationBaseChangeHomologyIso R A S B j ≪≫
      Functor.isoWhiskerRight (lineRepresentationEquivHomologyIso R A j).symm (Q').core ≪≫
      Functor.isoWhiskerLeft (E).inverse (lineRepresentationBaseChangeIso R A S B)

/-- Natural compatibility of the geometric reconstruction with change of base.
Both the character and the line, including automorphisms, are transported. -/
def lineRepresentationBaseChangeInverseIso :
    V ⋙ (E').inverse ≅ (E).inverse ⋙ U :=
  (((Functor.FullyFaithful.ofFullyFaithful (lineRepresentation S B)).whiskeringRight D).preimageIso
    (inverseComparison R A S B j))

/-- The extension of a parameterized line representation is the representation
of the pulled back character on the extended line. -/
def lineRepresentationBaseChangeFunctorIso :
    (E).functor ⋙ V ≅ U ⋙ (E').functor :=
  Functor.isoWhiskerLeft ((E).functor ⋙ V) (E').counitIso.symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (E).functor
      (lineRepresentationBaseChangeInverseIso R A S B j)) (E').functor ≪≫
    Functor.isoWhiskerRight (E).unitIso.symm (U ⋙ (E').functor)

@[simp↓]
theorem lineRepresentationBaseChange_inverse_fst (K : D) :
    ((E').inverse.obj ((V).obj K)).1.as =
      baseChangeCharacter S B ((E).inverse.obj K).1.as := by
  have he := Discrete.eq_of_hom ((lineRepresentationBaseChangeInverseIso R A S B j).hom.app K).1
  simpa only [Functor.comp_obj, linePairBaseChange_obj_fst] using he

/-- The scheme structure of the recovered section pulls back with the base. -/
theorem lineRepresentationBaseChange_inverse_ker (K : D) :
    RingHom.ker ((E').inverse.obj ((V).obj K)).1.as.toRingHom =
      (RingHom.ker ((E).inverse.obj K).1.as.toRingHom).map (algebraMap A B) := by
  rw [lineRepresentationBaseChange_inverse_fst, ker_baseChangeCharacter]

/-- The annihilator of the unique homology extends under arbitrary
base change of a derived line representation. -/
theorem lineRepresentationBaseChange_annihilator (K : D) :
    Module.annihilator B ((H').obj ((V).obj K).obj.of) =
      (Module.annihilator A ((H).obj K.obj.of)).map (algebraMap A B) := by
  simpa only [lineRepresentationEquiv_inverse_ker] using
    lineRepresentationBaseChange_inverse_ker R A S B j K

local notation "K₀" => I ⋙ Core.inclusion _
local notation "P'" => derivedExtendScalars (algebraMap R S)
local notation "Σ'" => singleFunctor (ModuleCat S) j

/-- On restriction to the base the comparison is with *derived* scalar
extension. Only the surviving line needs to be flat over the base. -/
def lineRepresentationBaseChangeRestrictIso :
    K₀ ⋙ (F).mapDerivedCategory ⋙ P' ≅
      V ⋙ I' ⋙ Core.inclusion _ ⋙ (G).mapDerivedCategory := by
  let t := (singleDegreeProperty R j 1).lift (K₀ ⋙ (F).mapDerivedCategory)
    fun K ↦ (lineRepresentationProperty_iff R A j K.obj).mp K.property
  exact Functor.isoWhiskerLeft t (fixedRankSingleBaseChangeIso (algebraMap R S) j 1) ≪≫
    Functor.isoWhiskerLeft K₀ (Functor.isoWhiskerRight
      ((F).mapDerivedCategoryCompHomologyFunctorIso j) (P ⋙ Σ')) ≪≫
    Functor.isoWhiskerLeft (K₀ ⋙ H) (Functor.isoWhiskerRight
      (restrictExtendPushoutIso R A S B) Σ') ≪≫
    Functor.isoWhiskerLeft (K₀ ⋙ H ⋙ Q') ((G).mapDerivedCategorySingleFunctor j).symm

/-- The line coordinate of reconstruction is the scalar extension of the
original line. The comparison is natural on the whole groupoid. -/
def lineRepresentationBaseChangeInverseSndIso :
    V ⋙ (E').inverse ⋙ CategoryTheory.Prod.snd _ _ ⋙ (invertibleModules S).ι.core ≅
      (E).inverse ⋙ CategoryTheory.Prod.snd _ _ ⋙ (invertibleModules R).ι.core ⋙ (P).core :=
  Functor.isoWhiskerLeft V (lineRepresentationEquivInverseSndIso S B j) ≪≫
    Functor.isoWhiskerRight (lineRepresentationBaseChangeHomologyIso R A S B j) (G).core ≪≫
    Functor.isoWhiskerLeft (I ⋙ (H).core) (restrictExtendPushoutIso R A S B).symm.core ≪≫
    Functor.isoWhiskerRight (lineRepresentationEquivInverseSndIso R A j).symm (P).core

@[simp] theorem lineRepresentationBaseChangeHomologyIso_hom_app_iso (K : D) :
    ((lineRepresentationBaseChangeHomologyIso R A S B j).hom.app K).iso =
      (H').mapIso (eqToIso (congrArg Core.of
        (lineRepresentationBaseChange_obj_obj R A S B j K))) ≪≫
      (singleFunctorCompHomologyFunctorIso _ j).app ((Q').obj ((H).obj K.obj.of)) := by
  erw [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans]
  rfl

@[simp] theorem lineRepresentationBaseChangeHomologyIso_inv_app_iso (K : D) :
    ((lineRepresentationBaseChangeHomologyIso R A S B j).inv.app K).iso =
      ((singleFunctorCompHomologyFunctorIso _ j).app ((Q').obj ((H).obj K.obj.of))).symm ≪≫
        (H').mapIso (eqToIso (congrArg Core.of
          (lineRepresentationBaseChange_obj_obj R A S B j K)).symm) := by
  erw [eqToIso_refl, Functor.mapIso_refl, Iso.trans_refl]
  rfl

@[simp] theorem lineRepresentationBaseChangeInverseIso_map_hom_app (K : D) :
    (lineRepresentation S B).map ((lineRepresentationBaseChangeInverseIso R A S B j).hom.app K) =
      (lineRepresentationEquivHomologyIso S B j).hom.app ((V).obj K) ≫
        (lineRepresentationBaseChangeHomologyIso R A S B j).hom.app K ≫
          (Q').core.map ((lineRepresentationEquivHomologyIso R A j).inv.app K) ≫
            (lineRepresentationBaseChangeIso R A S B).hom.app ((E).inverse.obj K) := by
  let t := ((Functor.FullyFaithful.ofFullyFaithful (lineRepresentation S B)).whiskeringRight D)
  exact congrArg (fun a ↦ a.app K) (t.map_preimage
    (X := V ⋙ (E').inverse) (Y := (E).inverse ⋙ U) (inverseComparison R A S B j).hom)

@[simp] theorem lineRepresentationBaseChangeInverseIso_map_inv_app (K : D) :
    (lineRepresentation S B).map ((lineRepresentationBaseChangeInverseIso R A S B j).inv.app K) =
      (((lineRepresentationBaseChangeIso R A S B).inv.app ((E).inverse.obj K) ≫
        (Q').core.map ((lineRepresentationEquivHomologyIso R A j).hom.app K)) ≫
          (lineRepresentationBaseChangeHomologyIso R A S B j).inv.app K) ≫
            (lineRepresentationEquivHomologyIso S B j).inv.app ((V).obj K) := by
  let t := ((Functor.FullyFaithful.ofFullyFaithful (lineRepresentation S B)).whiskeringRight D)
  exact congrArg (fun a ↦ a.app K) (t.map_preimage
    (Y := V ⋙ (E').inverse) (X := (E).inverse ⋙ U) (inverseComparison R A S B j).inv)

local notation "Pairs" => Discrete (A →ₐ[R] R) ×
  Core (ObjectProperty.FullSubcategory (invertibleModules R))

@[simp] theorem lineRepresentationBaseChangeFunctorIso_hom_app (p : Pairs) :
    (lineRepresentationBaseChangeFunctorIso R A S B j).hom.app p =
      (E').counitIso.inv.app ((V).obj ((E).functor.obj p)) ≫
        (E').functor.map ((lineRepresentationBaseChangeInverseIso R A S B j).hom.app
          ((E).functor.obj p)) ≫
        (E').functor.map ((U).map ((E).unitIso.inv.app p)) := by rfl

@[simp] theorem lineRepresentationBaseChangeFunctorIso_inv_app (p : Pairs) :
    (lineRepresentationBaseChangeFunctorIso R A S B j).inv.app p =
      ((E').functor.map ((U).map ((E).unitIso.hom.app p)) ≫
        (E').functor.map ((lineRepresentationBaseChangeInverseIso R A S B j).inv.app
          ((E).functor.obj p))) ≫
        (E').counitIso.hom.app ((V).obj ((E).functor.obj p)) := by rfl

@[simp] theorem lineRepresentationBaseChangeInverseSndIso_hom_app (K : D) :
    (lineRepresentationBaseChangeInverseSndIso R A S B j).hom.app K =
      (lineRepresentationEquivInverseSndIso S B j).hom.app ((V).obj K) ≫
        (G).core.map ((lineRepresentationBaseChangeHomologyIso R A S B j).hom.app K) ≫
        (restrictExtendPushoutIso R A S B).core.inv.app ((H).core.obj K.obj) ≫
        (P).core.map ((lineRepresentationEquivInverseSndIso R A j).inv.app K) := by rfl

@[simp] theorem lineRepresentationBaseChangeInverseSndIso_inv_app (K : D) :
    (lineRepresentationBaseChangeInverseSndIso R A S B j).inv.app K =
      (((P).core.map ((lineRepresentationEquivInverseSndIso R A j).hom.app K) ≫
        (restrictExtendPushoutIso R A S B).core.hom.app ((H).core.obj K.obj)) ≫
        (G).core.map ((lineRepresentationBaseChangeHomologyIso R A S B j).inv.app K)) ≫
        (lineRepresentationEquivInverseSndIso S B j).inv.app ((V).obj K) := by rfl

@[simp] theorem lineRepresentationBaseChangeRestrictIso_hom_app (K : D) :
    (lineRepresentationBaseChangeRestrictIso R A S B j).hom.app K =
      (fixedRankSingleBaseChangeIso (algebraMap R S) j 1).hom.app
        ⟨(F).mapDerivedCategory.obj K.obj.of,
          (lineRepresentationProperty_iff R A j _).mp K.property⟩ ≫
      (Σ').map ((P).map (((F).mapDerivedCategoryCompHomologyFunctorIso j).hom.app K.obj.of)) ≫
      (Σ').map ((restrictExtendPushoutIso R A S B).hom.app ((H).obj K.obj.of)) ≫
      ((G).mapDerivedCategorySingleFunctor j).inv.app ((Q').obj ((H).obj K.obj.of)) ≫
      (G).mapDerivedCategory.map
        (eqToHom (lineRepresentationBaseChange_obj_obj R A S B j K).symm).iso.hom := by
  change _ = _ ≫ _ ≫ _ ≫ _ ≫ (G).mapDerivedCategory.map (𝟙 _)
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

@[simp] theorem lineRepresentationBaseChangeRestrictIso_inv_app (K : D) :
    (lineRepresentationBaseChangeRestrictIso R A S B j).inv.app K =
      ((((G).mapDerivedCategory.map
        (eqToHom (lineRepresentationBaseChange_obj_obj R A S B j K)).iso.hom ≫
      ((G).mapDerivedCategorySingleFunctor j).hom.app ((Q').obj ((H).obj K.obj.of))) ≫
      (Σ').map ((restrictExtendPushoutIso R A S B).inv.app ((H).obj K.obj.of))) ≫
      (Σ').map ((P).map (((F).mapDerivedCategoryCompHomologyFunctorIso j).inv.app K.obj.of))) ≫
      (fixedRankSingleBaseChangeIso (algebraMap R S) j 1).inv.app
        ⟨(F).mapDerivedCategory.obj K.obj.of,
          (lineRepresentationProperty_iff R A j _).mp K.property⟩ := by
  change _ = ((((G).mapDerivedCategory.map (𝟙 _) ≫ _) ≫ _) ≫ _) ≫ _
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end DerivedCategory
