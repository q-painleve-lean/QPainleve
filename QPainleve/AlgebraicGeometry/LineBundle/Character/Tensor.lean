/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Character.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Tensor

/-!
# The unit and multiplication of character lines

An equivariant family of frames over a torsor identifies a line bundle with the
one attached to the character. Applying this to tensor products of frames gives
the multiplication isomorphism. The identity frame also gives the unit
isomorphism for any trivial character. Neither construction requires an origin.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {hJ : J ≤ fpqcTopology}
    (hZ : zariskiTopology ≤ J) {G : Sheaf (J.over S) GrpCat.{u + 1}}
    (φ : G ⟶ (sheafCompose (J.over S) GrpCat.uliftFunctor.{u + 1}).obj (GmGrp S J hJ))
    (P : Sheaf.Torsor G)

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

local instance : (J.over S).WEqualsLocallyBijective (Type (u + 1)) :=
  GrothendieckTopology.wEqualsLocallyBijective_type_max.{u + 1} _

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

section Unit

variable {φ} (h : ∀ (T : Over S) (g : G.obj.obj (op T)), φ.hom.app (op T) g = 1)

private def unitFrame (T : Over S) (_ : P.sheaf.obj.obj (op T)) :=
  (frameSheafObjEquiv (hJ := hJ) (𝟙_ S.Modules) T).symm (Iso.refl _)

include h in
private theorem unitFrame_smul (T : Over S) (g : G.obj.obj (op T)) (p : P.sheaf.obj.obj (op T)) :
    unitFrame (hJ := hJ) P T (g • p) = (show (GmGrp S J hJ).obj.obj (op T) from
      (φ.hom.app (op T) g).down) • unitFrame (hJ := hJ) P T p := by
  rw [h]
  exact (one_smul _ _).symm

/-- A trivial character canonically identifies the structure sheaf with its character line. -/
def characterLineUnitIso : 𝟙_ S.Modules ≅ characterLine hZ φ P :=
  (characterLineIsoOfFrames hZ φ P (unitFrame (hJ := hJ) P)
    (fun f _ ↦ (frameSheaf_map_frameSheafObjEquiv_symm_refl f.op).symm)
    (unitFrame_smul P h)).symm

/-- Every local section gives the same frame for a trivial character. -/
theorem pullback_map_characterLineUnitIso_hom (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (pullback T.hom).map (characterLineUnitIso hZ P h).hom =
      (characterFrame hZ φ P T p).hom := by
  have he := characterFrame_comp_isoOfFrames hZ φ P (unitFrame (hJ := hJ) P)
    (fun f _ ↦ (frameSheaf_map_frameSheafObjEquiv_symm_refl f.op).symm)
    (unitFrame_smul P h) T p
  rw [unitFrame, Equiv.apply_symm_apply] at he
  have hh := congrArg Iso.hom he
  change (characterFrame hZ φ P T p).hom ≫ (pullback T.hom).map (characterLineUnitIso hZ P h).inv =
    𝟙 _ at hh
  rw [← cancel_mono ((pullback T.hom).map (characterLineUnitIso hZ P h).inv), hh,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

end Unit

section Tensor

variable {φ} {ψ χ : G ⟶ (sheafCompose (J.over S) GrpCat.uliftFunctor.{u + 1}).obj (GmGrp S J hJ)}
    (hm : ∀ (T : Over S) (g : G.obj.obj (op T)),
      χ.hom.app (op T) g = φ.hom.app (op T) g * ψ.hom.app (op T) g)

local notation "A" => characterLine hZ φ P
local notation "B" => characterLine hZ ψ P

private def productFrame (φ ψ : G ⟶
    (sheafCompose (J.over S) GrpCat.uliftFunctor.{u + 1}).obj (GmGrp S J hJ))
    (T : Over S) (p : P.sheaf.obj.obj (op T)) :=
  (frameSheafTensor (characterLine hZ φ P) (characterLine hZ ψ P) hJ).hom.app (op T)
    (characterFrameSection hZ φ P T p, characterFrameSection hZ ψ P T p)

private theorem productFrame_map {T T' : Over S} (f : T ⟶ T') (p : P.sheaf.obj.obj (op T')) :
    productFrame hZ P φ ψ T (P.sheaf.obj.map f.op p) =
      (frameSheaf (A ⊗ B) hJ).obj.map f.op (productFrame hZ P φ ψ T' p) := by
  rw [productFrame, characterFrameSection_map, characterFrameSection_map]
  exact congrArg (fun a ↦ a (characterFrameSection hZ φ P T' p,
    characterFrameSection hZ ψ P T' p)) ((frameSheafTensor A B hJ).hom.naturality f.op)

include hm in
private theorem productFrame_smul (T : Over S) (g : G.obj.obj (op T))
    (p : P.sheaf.obj.obj (op T)) :
    productFrame hZ P φ ψ T (g • p) =
      (show (GmGrp S J hJ).obj.obj (op T) from (χ.hom.app (op T) g).down) •
        productFrame hZ P φ ψ T p := by
  rw [productFrame, characterFrameSection_smul, characterFrameSection_smul, hm,
    frameSheafTensor_hom_app_smul_left, frameSheafTensor_hom_app_smul_right, ← mul_smul]
  rfl

/-- Multiplication of characters induces tensor multiplication of the associated lines. -/
def characterLineMulIso : A ⊗ B ≅ characterLine hZ χ P :=
  (characterLineIsoOfFrames hZ χ P (productFrame hZ P φ ψ)
    (fun f p ↦ productFrame_map hZ P f p) (productFrame_smul hZ P hm)).symm

/-- Over any local section, multiplication carries the two frames to the product frame. -/
theorem frameTensor_comp_characterLineMulIso (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    frameTensor T.hom (characterFrame hZ φ P T p).hom (characterFrame hZ ψ P T p).hom ≫
      (pullback T.hom).map (characterLineMulIso hZ P hm).hom =
      (characterFrame hZ χ P T p).hom := by
  have h := characterFrame_comp_isoOfFrames hZ χ P (productFrame hZ P φ ψ)
    (fun f p ↦ productFrame_map hZ P f p) (productFrame_smul hZ P hm) T p
  rw [productFrame, frameSheafObjEquiv_frameSheafTensor_hom_app] at h
  have hh := congrArg Iso.hom h
  rw [Iso.trans_hom, asIso_hom, frameSheafObjEquiv_characterFrameSection,
    frameSheafObjEquiv_characterFrameSection] at hh
  change _ ≫ (pullback T.hom).map (characterLineMulIso hZ P hm).inv =
    frameTensor T.hom (characterFrame hZ φ P T p).hom (characterFrame hZ ψ P T p).hom at hh
  rw [← hh, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Tensor
end AlgebraicGeometry.Scheme.Modules
