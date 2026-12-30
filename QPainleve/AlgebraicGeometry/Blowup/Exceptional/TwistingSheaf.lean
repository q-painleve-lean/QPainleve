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

open Proj Scheme.Modules

variable {U : X.Opens} (hU : IsAffineOpen U)

local notation "J" => ideal I (Subtype.mk U hU)
local notation "E" => comap I (blowupToBase I)
local notation "j" => Scheme.IdealSheafData.blowupChart I hU

/-- After inclusion into the structure sheaf, the inverse chart comparison is
the usual map from the Rees twisting sheaf into the affine exceptional ideal. -/
@[reassoc (attr := simp), simp]
theorem restrictExceptionalIdealIsoTwistingSheaf_inv_comp_sheafι :
    (I.restrictExceptionalIdealIsoTwistingSheaf hU).inv ≫
        (Scheme.Modules.restrictFunctor j).map (E).sheafι ≫ (Scheme.Modules.restrictUnitIso j).hom =
      (affineBlowupExceptionalIdealIsoTwistingSheaf _ J).inv ≫
        (affineBlowupExceptionalIdeal J).sheafι := by
  have h := I.comap_blowupChart_comap_blowupToBase hU
  rw [← affineBlowupExceptionalIdeal_def] at h
  have he := eqToHom_sheafιUnit h.symm
  rw [sheafιUnit_def, sheafιUnit_def] at he
  rw [← restrictSheafIso_hom_sheafι, restrictExceptionalIdealIsoTwistingSheaf]
  dsimp only [Iso.trans_inv, eqToIso.inv]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, he]

/-- The generator `a t` of O(1) maps to the pullback of `a` on its standard chart. -/
@[simp] theorem restrictExceptionalIdealIsoTwistingSheaf_inv_app_chartGenerator
    (a : J) (V : (Proj (grade J)).Opens)
    (hV : V ≤ Proj.basicOpen (grade J) (monomialDegreeOne a.property)) :
    ((Scheme.Modules.restrictUnitIso j).hom.app V)
      (((Scheme.Modules.restrictFunctor j).map (E).sheafι).app V
        ((I.restrictExceptionalIdealIsoTwistingSheaf hU).inv.app V
          (twistingSheaf.chartGenerator 1 (monomialDegreeOne a.property)
            (monomialDegreeOne_mem_grade a.property) V hV))) =
      (Proj.toSpecCoeff (grade J)).appLE ⊤ V le_top
        ((Scheme.ΓSpecIso Γ(X, U)).inv (a : Γ(X, U))) := by
  have he := congrArg (fun φ ↦ φ.app V)
    (I.restrictExceptionalIdealIsoTwistingSheaf_inv_comp_sheafι hU)
  dsimp only at he
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app] at he
  exact (ConcreteCategory.congr_hom he _).trans
    (affineBlowupExceptionalIdealIsoTwistingSheaf_inv_app_chartGenerator a V hV)

end AlgebraicGeometry.Scheme.IdealSheafData
