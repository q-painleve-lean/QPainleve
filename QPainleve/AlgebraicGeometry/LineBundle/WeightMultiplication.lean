/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight
public import QPainleve.AlgebraicGeometry.LineBundle.CharacterTensor

/-!
# Products and the unit of weight lines

The multiplication of characters gives the tensor product law. The frame at
any local section of the torsor identifies that product with ordinary
multiplication and identifies the neutral weight with the structure sheaf.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    (P : Sheaf.Torsor G)

/-- Tensor multiplication on weight lines. -/
def mulIso (m n : M) :
    χ.weightLine hJ hZ m P ⊗ χ.weightLine hJ hZ n P ≅ χ.weightLine hJ hZ (m * n) P :=
  characterLineMulIso hZ P (χ.character_mul hJ m n)

/-- At each origin the frame of a product is the product of the frames. -/
@[reassoc (attr := simp)] theorem frame_mul (m n : M) (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    frameTensor T.hom (χ.weightFrame hJ hZ m P T p).hom (χ.weightFrame hJ hZ n P T p).hom ≫
      (pullback T.hom).map (χ.mulIso hJ hZ P m n).hom =
      (χ.weightFrame hJ hZ (m * n) P T p).hom :=
  frameTensor_comp_characterLineMulIso hZ P (χ.character_mul hJ m n) T p

private def unitFrame (T : Over S) (_ : P.sheaf.obj.obj (op T)) :=
  (frameSheafObjEquiv (hJ := hJ) (𝟙_ S.Modules) T).symm (Iso.refl _)

private theorem unitFrame_smul (T : Over S) (g : G.obj.obj (op T)) (p : P.sheaf.obj.obj (op T)) :
    unitFrame hJ P T (g • p) = (show (GmGrp S J hJ).obj.obj (op T) from
      ((χ.character hJ 1).hom.app (op T) g).down) • unitFrame hJ P T p := by
  rw [χ.character_one]
  exact (one_smul _ _).symm

/-- The neutral character identifies the structure sheaf with its weight line. -/
def unitIso : 𝟙_ S.Modules ≅ χ.weightLine hJ hZ 1 P :=
  (characterLineIsoOfFrames hZ (χ.character hJ 1) P (unitFrame hJ P)
    (fun f _ ↦ (frameSheaf_map_frameSheafObjEquiv_symm_refl f.op).symm)
    (χ.unitFrame_smul hJ P)).symm

/-- The neutral frame is independent of the chosen local section. -/
theorem frame_one (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (pullback T.hom).map (χ.unitIso hJ hZ P).hom = (χ.weightFrame hJ hZ 1 P T p).hom := by
  have h := characterFrame_comp_isoOfFrames hZ (χ.character hJ 1) P (unitFrame hJ P)
    (fun f _ ↦ (frameSheaf_map_frameSheafObjEquiv_symm_refl f.op).symm)
    (χ.unitFrame_smul hJ P) T p
  rw [unitFrame, Equiv.apply_symm_apply] at h
  have hh := congrArg Iso.hom h
  change (χ.weightFrame hJ hZ 1 P T p).hom ≫ (pullback T.hom).map (χ.unitIso hJ hZ P).inv =
    𝟙 _ at hh
  rw [← cancel_mono ((pullback T.hom).map (χ.unitIso hJ hZ P).inv), hh,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

/-- Equality of maps from a weight line can be checked on the local torsor frames. -/
theorem hom_ext {m : M} {L : S.Modules} (f g : χ.weightLine hJ hZ m P ⟶ L)
    (h : ∀ (T : Over S) (p : P.sheaf.obj.obj (op T)),
      (χ.weightFrame hJ hZ m P T p).hom ≫ (pullback T.hom).map f =
      (χ.weightFrame hJ hZ m P T p).hom ≫ (pullback T.hom).map g) : f = g := by
  refine Hom.ext_of_coversTop hJ f g P.coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  exact (cancel_epi (χ.weightFrame hJ hZ m P T p).hom).mp (h T p)

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
