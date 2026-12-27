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

/-- The inverse unit comparison sends every neutral frame to the identity. -/
@[reassoc (attr := simp)]
theorem characterFrame_comp_characterLineUnitIso_inv (T : Over S)
    (p : P.sheaf.obj.obj (op T)) :
    (characterFrame hZ φ P T p).hom ≫ (pullback T.hom).map (characterLineUnitIso hZ P h).inv =
      𝟙 _ := by
  have he := characterFrame_comp_isoOfFrames hZ φ P (unitFrame (hJ := hJ) P)
    (fun f _ ↦ (frameSheaf_map_frameSheafObjEquiv_symm_refl f.op).symm)
    (unitFrame_smul P h) T p
  rw [unitFrame, Equiv.apply_symm_apply] at he
  exact congrArg Iso.hom he

/-- Every local section gives the same frame for a trivial character. -/
theorem pullback_map_characterLineUnitIso_hom (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (pullback T.hom).map (characterLineUnitIso hZ P h).hom =
      (characterFrame hZ φ P T p).hom := by
  have hh := characterFrame_comp_characterLineUnitIso_inv hZ P h T p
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

/-- The inverse product map decomposes the frame at a section into the two factors. -/
@[reassoc (attr := simp)]
theorem characterFrame_comp_characterLineMulIso_inv (T : Over S)
    (p : P.sheaf.obj.obj (op T)) :
    (characterFrame hZ χ P T p).hom ≫ (pullback T.hom).map (characterLineMulIso hZ P hm).inv =
      frameTensor T.hom (characterFrame hZ φ P T p).hom (characterFrame hZ ψ P T p).hom := by
  have h := characterFrame_comp_isoOfFrames hZ χ P (productFrame hZ P φ ψ)
    (fun f p ↦ productFrame_map hZ P f p) (productFrame_smul hZ P hm) T p
  rw [productFrame, frameSheafObjEquiv_frameSheafTensor_hom_app] at h
  have hh := congrArg Iso.hom h
  rw [Iso.trans_hom, asIso_hom, frameSheafObjEquiv_characterFrameSection,
    frameSheafObjEquiv_characterFrameSection] at hh
  exact hh

/-- Over any local section, multiplication carries the two frames to the product frame. -/
@[reassoc (attr := simp)]
theorem frameTensor_comp_characterLineMulIso (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    frameTensor T.hom (characterFrame hZ φ P T p).hom (characterFrame hZ ψ P T p).hom ≫
      (pullback T.hom).map (characterLineMulIso hZ P hm).hom =
      (characterFrame hZ χ P T p).hom := by
  have hh := characterFrame_comp_characterLineMulIso_inv hZ P hm T p
  rw [← hh, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Tensor
end AlgebraicGeometry.Scheme.Modules
