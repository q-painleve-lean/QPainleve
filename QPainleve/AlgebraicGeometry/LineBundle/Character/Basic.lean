/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Equivalence
public import QPainleve.CategoryTheory.Sites.Torsor.ULift

/-!
# The line bundle associated to a character

A character extends the structure group of a torsor to the multiplicative group.
Each local section gives a frame of the resulting line bundle. With the left
action on frames, translation precomposes the frame with the inverse character.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory TauCeti.AlgebraicGeometry
open Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ fpqcTopology}
    (hZ : zariskiTopology ≤ J) {G : Sheaf (J.over S) GrpCat.{u + 1}}
    (φ : G ⟶ (sheafCompose (J.over S) GrpCat.uliftFunctor.{u + 1}).obj (GmGrp S J hJ))
    (P : Sheaf.Torsor G)

-- Specify the lifting universe in the large-site local bijectivity instance.
local instance : (J.over S).WEqualsLocallyBijective (Type (u + 1)) :=
  GrothendieckTopology.wEqualsLocallyBijective_type_max.{u + 1} _

private def liftedFrameComparison (A : Sheaf.Torsor (GmGrp S J hJ)) :
    (Sheaf.Torsor.uliftEquivalence.{u + 1} (GmGrp S J hJ)).functor.obj A ≅ A.ulift.{u + 1} :=
  (eqToIso (Sheaf.Torsor.uliftEquivalence_functor.{u + 1} (GmGrp S J hJ))).app A ≪≫
    Sheaf.Torsor.uliftFunctorObjIso (GmGrp S J hJ) A

private theorem liftedFrameComparison_naturality {A B : Sheaf.Torsor (GmGrp S J hJ)}
    (f : A ⟶ B) :
    (Sheaf.Torsor.uliftEquivalence.{u + 1} (GmGrp S J hJ)).functor.map f ≫
        (liftedFrameComparison B).hom =
      (liftedFrameComparison A).hom ≫ Sheaf.Torsor.uliftMap.{u + 1} f := by
  simp only [liftedFrameComparison, Iso.trans_hom, Iso.app_hom, Category.assoc,
    NatTrans.naturality_assoc, Sheaf.Torsor.uliftFunctor_map]

/-- Extension along the character followed by the inverse of the frame equivalence. -/
def characterLineFunctor : Sheaf.Torsor G ⥤ Core (InvertibleSheaf S) :=
  Sheaf.Torsor.mapFunctor φ ⋙
    (Sheaf.Torsor.uliftEquivalence.{u + 1} (GmGrp S J hJ)).inverse ⋙
      (frameTorsorFunctor hJ hZ).asEquivalence.inverse

/-- The line bundle associated to a torsor by a character. -/
@[expose] def characterLine : S.Modules :=
  ((characterLineFunctor hZ φ).obj P).of.obj

instance : SheafOfModules.isInvertible S (characterLine hZ φ P) :=
  ((characterLineFunctor hZ φ).obj P).of.property

/-- Extension along the character identifies the associated torsor with lifted frames. -/
def characterFrameIso :
    P.map φ ≅ (frameTorsor (characterLine hZ φ P) hJ hZ).ulift.{u + 1} :=
  ((frameTorsorFunctor hJ hZ).asEquivalence.trans
    (Sheaf.Torsor.uliftEquivalence.{u + 1} (GmGrp S J hJ))).counitIso.symm.app (P.map φ) ≪≫
    liftedFrameComparison _

/-- A point of the torsor gives a frame of its character line. -/
def characterFrameSection (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (frameSheaf (characterLine hZ φ P) hJ).obj.obj (op T) :=
  (((frameTorsor (characterLine hZ φ P) hJ hZ).uliftSectionsEquiv (op T)).symm
    ((characterFrameIso hZ φ P).hom.hom.hom.app (op T) ((P.toMap φ).hom.app (op T) p))).down

/-- The frame of the pulled back character line determined by a torsor section. -/
def characterFrame (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (pullback T.hom).obj (𝟙_ S.Modules) ≅
      (pullback T.hom).obj (characterLine hZ φ P) :=
  frameSheafObjEquiv _ T (characterFrameSection hZ φ P T p)

/-- Viewing the frame section as a trivialization gives the character frame. -/
@[simp] theorem frameSheafObjEquiv_characterFrameSection (T : Over S)
    (p : P.sheaf.obj.obj (op T)) :
    frameSheafObjEquiv _ T (characterFrameSection hZ φ P T p) = characterFrame hZ φ P T p := by
  rfl

/-- Extension of the structure group transports translations to the action on frames. -/
theorem characterFrameSection_smul (T : Over S) (g : G.obj.obj (op T))
    (p : P.sheaf.obj.obj (op T)) :
    characterFrameSection hZ φ P T (g • p) =
      (show (GmGrp S J hJ).obj.obj (op T) from (φ.hom.app (op T) g).down) •
        characterFrameSection hZ φ P T p := by
  let Q := frameTorsor (characterLine hZ φ P) hJ hZ
  let e := Q.uliftSectionsEquiv.{u + 1} (op T)
  apply (Equiv.ulift.symm.trans e).injective
  simp only [Equiv.trans_apply, Equiv.ulift_symm_apply]
  rw [← Sheaf.Torsor.ulift_smul Q (φ.hom.app (op T) g)]
  simp only [characterFrameSection, e, Q, ULift.up_down, Equiv.apply_symm_apply,
    Sheaf.Torsor.toMap_smul, Sheaf.Torsor.Hom.map_smul]

/-- A translated section gives a frame precomposed by the inverse of its character. -/
theorem characterFrame_smul (T : Over S) (g : G.obj.obj (op T))
    (p : P.sheaf.obj.obj (op T)) :
    characterFrame hZ φ P T (g • p) =
      asIso (globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules))
        ↑((GmGrpObjEquiv (hJ := hJ) T).symm (φ.hom.app (op T) g).down)⁻¹) ≪≫
          characterFrame hZ φ P T p := by
  rw [characterFrame, characterFrameSection_smul]
  exact frameSheafObjEquiv_smul _ (op T) _ _

/-- Restricting the torsor section restricts the corresponding frame. -/
@[simp] theorem characterFrameSection_map {T T' : Over S} (f : T ⟶ T')
    (p : P.sheaf.obj.obj (op T')) :
    characterFrameSection hZ φ P T (P.sheaf.obj.map f.op p) =
      (frameSheaf (characterLine hZ φ P) hJ).obj.map f.op (characterFrameSection hZ φ P T' p) := by
  let Q := frameTorsor (characterLine hZ φ P) hJ hZ
  let e := Q.uliftSectionsEquiv.{u + 1} (op T)
  apply (Equiv.ulift.symm.trans e).injective
  simp only [Equiv.trans_apply, Equiv.ulift_symm_apply]
  rw [← Sheaf.Torsor.ulift_map_uliftSectionsEquiv Q f.op]
  simp only [characterFrameSection, e, Q, ULift.up_down, Equiv.apply_symm_apply]
  exact NatTrans.naturality_apply
    ((P.toMap φ).hom ≫ (characterFrameIso hZ φ P).hom.hom.hom) f.op p

/-- Formation of a character frame commutes with pullback on the site. -/
@[simp] theorem characterFrame_map_hom {T T' : Over S} (f : T ⟶ T')
    (p : P.sheaf.obj.obj (op T')) :
    (characterFrame hZ φ P T (P.sheaf.obj.map f.op p)).hom =
      pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ S.Modules) (M₂ := characterLine hZ φ P)
        (f₁ := T'.hom) (f₂ := T'.hom) (characterFrame hZ φ P T' p).hom f.left T.hom T.hom
        (Over.w f) (Over.w f) := by
  rw [characterFrame, characterFrameSection_map]
  exact frameSheafObjEquiv_map_hom _ f _

/-- The inverse trivialization likewise commutes with pullback. -/
@[simp] theorem characterFrame_map_inv {T T' : Over S} (f : T ⟶ T')
    (p : P.sheaf.obj.obj (op T')) :
    (characterFrame hZ φ P T (P.sheaf.obj.map f.op p)).inv =
      pullHom (F := modulesPseudofunctor) (M₁ := characterLine hZ φ P) (M₂ := 𝟙_ S.Modules)
        (f₁ := T'.hom) (f₂ := T'.hom) (characterFrame hZ φ P T' p).inv f.left T.hom T.hom
        (Over.w f) (Over.w f) := by
  rw [characterFrame, characterFrameSection_map]
  exact frameSheafObjEquiv_map_inv _ f _

/-- The extension map, followed by the frame comparison, sends a torsor
section to the lift of its associated frame. -/
@[simp] theorem characterFrameIso_toMap (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (characterFrameIso hZ φ P).hom.hom.hom.app (op T) ((P.toMap φ).hom.app (op T) p) =
      (frameTorsor (characterLine hZ φ P) hJ hZ).uliftSectionsEquiv.{u + 1} (op T)
        (ULift.up (characterFrameSection hZ φ P T p)) := by
  simp only [characterFrameSection, ULift.up_down, Equiv.apply_symm_apply]

/-- Maps from the character line are determined on torsor frames. -/
theorem characterLine_hom_ext {L : S.Modules} (f g : characterLine hZ φ P ⟶ L)
    (h : ∀ (T : Over S) (p : P.sheaf.obj.obj (op T)),
      (characterFrame hZ φ P T p).hom ≫ (pullback T.hom).map f =
      (characterFrame hZ φ P T p).hom ≫ (pullback T.hom).map g) : f = g := by
  refine Hom.ext_of_coversTop hJ f g P.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  exact (cancel_epi (characterFrame hZ φ P T p).hom).mp (h T p)

section Frames

variable {L : S.Modules} [SheafOfModules.isInvertible S L]
    (e : ∀ T : Over S, P.sheaf.obj.obj (op T) → (frameSheaf L hJ).obj.obj (op T))
    (hn : ∀ {T T' : Over S} (f : T ⟶ T') p,
      e T (P.sheaf.obj.map f.op p) = (frameSheaf L hJ).obj.map f.op (e T' p))
    (he : ∀ (T : Over S) (g : G.obj.obj (op T)) p,
      e T (g • p) = (show (GmGrp S J hJ).obj.obj (op T) from
        (φ.hom.app (op T) g).down) • e T p)

local notation "F" => frameTorsor L hJ hZ

private def frameFamily : P.sheaf ⟶ (F).ulift.{u + 1}.sheaf :=
  ObjectProperty.homMk
    { app T := ↾fun p ↦ (F).uliftSectionsEquiv T (ULift.up (e T.unop p))
      naturality T T' f := by
        ext p
        change (F).uliftSectionsEquiv T' (ULift.up (e _ (P.sheaf.obj.map f p))) =
          (F).ulift.{u + 1}.sheaf.obj.map f ((F).uliftSectionsEquiv T (ULift.up (e _ p)))
        rw [Sheaf.Torsor.ulift_map_uliftSectionsEquiv]
        exact congrArg (fun x ↦ (F).uliftSectionsEquiv.{u + 1} T' (ULift.up x)) (hn f.unop p) }

private def liftedFrameMap : P.map φ ⟶ (F).ulift.{u + 1} :=
  Sheaf.Torsor.mapLift (frameFamily hZ P e hn) fun T g p ↦ by
    change (F).uliftSectionsEquiv T (ULift.up (e _ (g • p))) =
      φ.hom.app T g • (F).uliftSectionsEquiv T (ULift.up (e _ p))
    rw [Sheaf.Torsor.ulift_smul, he]

private def frameComparison :
    frameTorsor (characterLine hZ φ P) hJ hZ ≅ F :=
  Sheaf.Torsor.isoOfUliftIso ((characterFrameIso hZ φ P).symm ≪≫
    asIso (liftedFrameMap hZ φ P e hn he))

private theorem frameComparison_apply (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (frameComparison hZ φ P e hn he).hom.hom.hom.app (op T)
      (characterFrameSection hZ φ P T p) = e T p := by
  let a := characterFrameIso hZ φ P
  have hh : P.toMap φ ≫ (liftedFrameMap hZ φ P e hn he).hom = frameFamily hZ P e hn :=
    Sheaf.Torsor.toMap_mapLift _ _
  have hx := congrArg (fun u ↦ u.hom.app (op T) p) hh
  have ha := congrArg (fun u ↦ u.hom.hom.app (op T) ((P.toMap φ).hom.app (op T) p))
    a.hom_inv_id
  simp only [Sheaf.Torsor.comp_hom, Sheaf.Torsor.id_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.comp_app, NatTrans.id_app, types_comp_apply,
    types_id_apply, a] at hx ha
  rw [frameComparison, Sheaf.Torsor.isoOfUliftIso_hom_app]
  simp only [Iso.trans_hom,
    Iso.symm_hom, asIso_hom, Sheaf.Torsor.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, types_comp_apply]
  erw [← characterFrameIso_toMap hZ φ P T p, ha, hx]
  exact congrArg ULift.down ((F).uliftSectionsEquiv.{u + 1} (op T) |>.symm_apply_apply _)

private def coreComparison : (characterLineFunctor hZ φ).obj P ⟶
    (⟨⟨L, inferInstance⟩⟩ : Core (InvertibleSheaf S)) :=
  (frameTorsorFunctor hJ hZ).preimage (frameComparison hZ φ P e hn he).hom

/-- A natural equivariant frame over a torsor identifies its character line with the target. -/
def characterLineIsoOfFrames : characterLine hZ φ P ≅ L :=
  (SheafOfModules.isInvertible S).ι.mapIso (coreComparison hZ φ P e hn he).iso

/-- The comparison sends the tautological frame to the prescribed frame. -/
@[simp]
theorem characterFrame_comp_isoOfFrames (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    characterFrame hZ φ P T p ≪≫
      (pullback T.hom).mapIso (characterLineIsoOfFrames hZ φ P e hn he) =
      frameSheafObjEquiv L T (e T p) := by
  have hc := frameTorsorFunctor_map_hom_app hJ hZ (coreComparison hZ φ P e hn he)
    (op T) (characterFrameSection hZ φ P T p)
  have hm : (frameTorsorFunctor hJ hZ).map (coreComparison hZ φ P e hn he) =
      (frameComparison hZ φ P e hn he).hom := Functor.map_preimage _ _
  rw [hm] at hc
  rw [← frameSheafObjEquiv_characterFrameSection]
  exact (frameSheafObjEquiv_frameMapOfIso (hJ := hJ)
    (characterLineIsoOfFrames hZ φ P e hn he) T (characterFrameSection hZ φ P T p)).symm.trans
      (congrArg (frameSheafObjEquiv L T) (hc.symm.trans
        (frameComparison_apply hZ φ P e hn he T p)))

/-- The prescribed values on the frames determine the comparison uniquely. -/
theorem characterLineIsoOfFrames_unique (i : characterLine hZ φ P ≅ L)
    (hi : ∀ (T : Over S) (p : P.sheaf.obj.obj (op T)),
      characterFrame hZ φ P T p ≪≫ (pullback T.hom).mapIso i = frameSheafObjEquiv L T (e T p)) :
    i = characterLineIsoOfFrames hZ φ P e hn he := by
  apply Iso.ext
  refine characterLine_hom_ext hZ φ P _ _ fun T p ↦ ?_
  exact congrArg Iso.hom ((hi T p).trans
    (characterFrame_comp_isoOfFrames hZ φ P e hn he T p).symm)

end Frames

variable {P} {Q : Sheaf.Torsor G}

/-- The isomorphism of character lines induced by a morphism of torsors. -/
def characterLineIso (f : P ⟶ Q) : characterLine hZ φ P ≅ characterLine hZ φ Q :=
  (SheafOfModules.isInvertible S).ι.mapIso ((characterLineFunctor hZ φ).map f).iso

@[simp] theorem characterLineIso_id :
    characterLineIso hZ φ (𝟙 P) = Iso.refl (characterLine hZ φ P) := by
  simp [characterLineIso, characterLine]

@[simp] theorem characterLineIso_comp {U : Sheaf.Torsor G} (f : P ⟶ Q) (g : Q ⟶ U) :
    characterLineIso hZ φ (f ≫ g) = characterLineIso hZ φ f ≪≫ characterLineIso hZ φ g := by
  simp [characterLineIso, characterLine]

/-- Forgetting invertibility sends the functorial map to the induced line isomorphism. -/
@[simp] theorem characterLineFunctor_map_iso (f : P ⟶ Q) :
    (SheafOfModules.isInvertible S).ι.mapIso ((characterLineFunctor hZ φ).map f).iso =
      characterLineIso hZ φ f := (rfl)

/-- A morphism of torsors transports the associated frame torsors naturally. -/
theorem characterFrameIso_naturality (f : P ⟶ Q) :
    (Sheaf.Torsor.mapFunctor φ).map f ≫ (characterFrameIso hZ φ Q).hom =
      (characterFrameIso hZ φ P).hom ≫ Sheaf.Torsor.uliftMap.{u + 1}
        ((frameTorsorFunctor hJ hZ).map ((characterLineFunctor hZ φ).map f)) := by
  have hn := ((frameTorsorFunctor hJ hZ).asEquivalence.trans
    (Sheaf.Torsor.uliftEquivalence.{u + 1} (GmGrp S J hJ))).counitIso.inv.naturality
      ((Sheaf.Torsor.mapFunctor φ).map f)
  unfold characterFrameIso
  erw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc]
  erw [hn, Category.assoc,
    liftedFrameComparison_naturality ((frameTorsorFunctor hJ hZ).map
      ((characterLineFunctor hZ φ).map f))]
  exact (Category.assoc _ _ _).symm

/-- Applying the induced line isomorphism to a frame agrees with transporting
the section in the original torsor. -/
@[simp]
theorem characterFrame_naturality (f : P ⟶ Q) (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    characterFrame hZ φ P T p ≪≫ (pullback T.hom).mapIso (characterLineIso hZ φ f) =
      characterFrame hZ φ Q T (f.hom.hom.app (op T) p) := by
  have hn := congrArg (fun a ↦ a.hom.hom.app (op T) ((P.toMap φ).hom.app (op T) p))
    (characterFrameIso_naturality hZ φ f)
  have ht := congrArg (fun a ↦ a.hom.app (op T) p) (Sheaf.Torsor.toMap_mapFunctor_map φ f)
  change ((Sheaf.Torsor.mapFunctor φ).map f).hom.hom.app (op T)
    ((P.toMap φ).hom.app (op T) p) = (Q.toMap φ).hom.app (op T) (f.hom.hom.app (op T) p) at ht
  change (characterFrameIso hZ φ Q).hom.hom.hom.app (op T)
    (((Sheaf.Torsor.mapFunctor φ).map f).hom.hom.app (op T) ((P.toMap φ).hom.app (op T) p)) =
    (Sheaf.Torsor.uliftMap.{u + 1} ((frameTorsorFunctor hJ hZ).map
      ((characterLineFunctor hZ φ).map f))).hom.hom.app (op T)
        ((characterFrameIso hZ φ P).hom.hom.hom.app (op T) ((P.toMap φ).hom.app (op T) p)) at hn
  erw [ht, characterFrameIso_toMap, characterFrameIso_toMap,
    Sheaf.Torsor.uliftMap_hom_app_uliftSectionsEquiv] at hn
  have hu := ULift.up_injective
    (((frameTorsor (characterLine hZ φ Q) hJ hZ).uliftSectionsEquiv.{u + 1} (op T)).injective hn)
  erw [frameTorsorFunctor_map_hom_app] at hu
  erw [characterFrame, characterFrame, hu, frameSheafObjEquiv_frameMapOfIso]
  rfl

/-- The morphism of character lines takes a local frame to the transported frame. -/
@[reassoc (attr := simp)]
theorem characterFrame_naturality_hom (f : P ⟶ Q) (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (characterFrame hZ φ P T p).hom ≫ (pullback T.hom).map (characterLineIso hZ φ f).hom =
      (characterFrame hZ φ Q T (f.hom.hom.app (op T) p)).hom :=
  congrArg Iso.hom (characterFrame_naturality hZ φ f T p)

end AlgebraicGeometry.Scheme.Modules
