/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.TwistingSheaf
public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.IdealSheaf.Restriction

/-! # The exceptional ideal on a blowup chart -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry reesAlgebra

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- On the blowup over an affine open the exceptional ideal is the degree-one
twisting sheaf of the Rees algebra. -/
def restrictExceptionalIdealIsoTwistingSheaf {U : X.Opens} (hU : IsAffineOpen U) :
    (I.comap I.blowupToBase).sheaf.restrict (I.blowupChart hU) ≅
      Proj.twistingSheaf (grade (I.ideal ⟨U, hU⟩)) 1 := by
  have h := I.comap_blowupChart_comap_blowupToBase hU
  rw [← affineBlowupExceptionalIdeal_def] at h
  exact (I.comap I.blowupToBase).restrictSheafIso _ ≪≫
    eqToIso (congrArg (fun J ↦ J.sheaf) h) ≪≫
    affineBlowupExceptionalIdealIsoTwistingSheaf _ _

end AlgebraicGeometry.Scheme.IdealSheafData
