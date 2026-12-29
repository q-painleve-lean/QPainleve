/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-! # The canonical map into a positive Cartier twist -/

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- Evaluation identifies the positive twist tensored with the Cartier ideal
with the structure sheaf. -/
def IsEffectiveCartier.dualTensorIdealIso (hI : I.IsEffectiveCartier) :
    hI.toInvertibleSheaf.dual.obj ⊗ I.sheaf ≅ 𝟙_ X.Modules :=
  let L := hI.toInvertibleSheaf
  (tensorLeft L.dual.obj).mapIso (eqToIso hI.toInvertibleSheaf_obj.symm) ≪≫
    (SheafOfModules.isInvertible X).ι.mapIso L.dualTensorUnitIso

@[simp] theorem IsEffectiveCartier.dualTensorIdealIso_inv (hI : I.IsEffectiveCartier) :
    hI.dualTensorIdealIso.inv =
      hI.toInvertibleSheaf.dualTensorUnitIso.inv.hom ≫
        hI.toInvertibleSheaf.dual.obj ◁ eqToHom hI.toInvertibleSheaf_obj := by rfl

/-- The inclusion into the positive twist by a Cartier divisor, obtained
by tensoring the ideal inclusion with its inverse. -/
def IsEffectiveCartier.toPositiveTwist (hI : I.IsEffectiveCartier) (M : X.Modules) :
    M ⟶ M ⊗ hI.toInvertibleSheaf.dual.obj :=
  (ρ_ M).inv ≫ M ◁ (hI.dualTensorIdealIso.inv ≫ I.tensorSheafι hI.toInvertibleSheaf.dual.obj)

theorem IsEffectiveCartier.toPositiveTwist_def (hI : I.IsEffectiveCartier) (M : X.Modules) :
    hI.toPositiveTwist M =
      (ρ_ M).inv ≫ M ◁ (hI.dualTensorIdealIso.inv ≫ I.tensorSheafι hI.toInvertibleSheaf.dual.obj) :=
  by rfl

/-- Express the canonical map as tensoring by the global section
corresponding to the inclusion of the Cartier ideal. -/
theorem IsEffectiveCartier.toPositiveTwist_eq_tensorWithSection
    (hI : I.IsEffectiveCartier) (M : X.Modules) :
    hI.toPositiveTwist M = M.tensorWithSection (hI.toInvertibleSheaf.dual.obj.unitHomEquivTop
      (hI.dualTensorIdealIso.inv ≫ I.tensorSheafι hI.toInvertibleSheaf.dual.obj)) := by
  rw [toPositiveTwist_def, Modules.tensorWithSection_def, Equiv.symm_apply_apply]
  rfl

@[reassoc] theorem IsEffectiveCartier.toPositiveTwist_naturality
    (hI : I.IsEffectiveCartier) {M N : X.Modules} (φ : M ⟶ N) :
    φ ≫ hI.toPositiveTwist N = hI.toPositiveTwist M ≫ φ ▷ hI.toInvertibleSheaf.dual.obj := by
  rw [toPositiveTwist_eq_tensorWithSection, toPositiveTwist_eq_tensorWithSection,
    Modules.tensorWithSection_comp_whiskerRight]

end AlgebraicGeometry.Scheme.IdealSheafData
