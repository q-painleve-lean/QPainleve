/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Basic
public import QPainleve.AlgebraicGeometry.LineBundle.Character.Tensor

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

/-- The inverse product takes the frame of a product to the tensor of the frames. -/
@[reassoc (attr := simp)]
theorem frame_mul_inv (m n : M) (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (χ.weightFrame hJ hZ (m * n) P T p).hom ≫ (pullback T.hom).map (χ.mulIso hJ hZ P m n).inv =
      frameTensor T.hom (χ.weightFrame hJ hZ m P T p).hom (χ.weightFrame hJ hZ n P T p).hom :=
  characterFrame_comp_characterLineMulIso_inv hZ P (χ.character_mul hJ m n) T p

/-- The neutral character identifies the structure sheaf with its weight line. -/
def unitIso : 𝟙_ S.Modules ≅ χ.weightLine hJ hZ 1 P :=
  characterLineUnitIso hZ P (χ.character_one hJ)

/-- The neutral frame is independent of the chosen local section. -/
theorem frame_one (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (pullback T.hom).map (χ.unitIso hJ hZ P).hom = (χ.weightFrame hJ hZ 1 P T p).hom :=
  pullback_map_characterLineUnitIso_hom hZ P (χ.character_one hJ) T p

/-- The inverse unit carries the neutral frame to the identity. -/
@[reassoc (attr := simp)]
theorem frame_one_inv (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (χ.weightFrame hJ hZ 1 P T p).hom ≫ (pullback T.hom).map (χ.unitIso hJ hZ P).inv = 𝟙 _ :=
  characterFrame_comp_characterLineUnitIso_inv hZ P (χ.character_one hJ) T p

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
