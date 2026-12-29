/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor
public import TauCeti.RingTheory.Iwasawa.Char.Divisor
import TauCeti.RingTheory.Length.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-! # Affine computation of the torsion divisor -/

public section

universe u

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

/-- On an affine neighbourhood of a codimension-one point, the multiplicity
is the characteristic divisor coefficient of the module of sections. -/
theorem coeff_torsionDivisor_eq_charDivisor {X : Scheme.{u}} [IrreducibleSpace X]
    [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hM : genericPoint X ∉ M.stalkSupport) (p : CodimensionOnePoint X)
    (U : X.affineOpens) (hpU : (p : X) ∈ U.val) :
    WeilDivisor.coeff (M.torsionDivisor hM) p =
      (TauCeti.Iwasawa.charDivisor Γ(X, U.val) Γ(M, U.val)
        (U.property.primeIdealOf ⟨p, hpU⟩) : ℤ) := by
  let y : U.val := ⟨p, hpU⟩
  let := X.presheaf.algebra_section_stalk y
  let := M.moduleSectionStalk y
  let := M.isScalarTower_sectionStalk y
  have := IsLocallyNoetherian.component_noetherian U
  have := M.finite_sections_of_isAffineOpen U.val U.property
  have := M.isLocalizedModule_germₗ y U.property
  have := U.property.isLocalization_stalk y
  have hh : (U.property.primeIdealOf y).asIdeal.height = 1 := by
    have := U.property.isOpenImmersion_fromSpec
    rw [idealHeight_eq_coheight Γ(X, U.val) (U.property.primeIdealOf y),
      ← coheight_eq_of_isOpenImmersion U.property.fromSpec (x := U.property.primeIdealOf y),
      U.property.fromSpec_primeIdealOf y]
    exact p.property
  rw [coeff_torsionDivisor, TauCeti.Iwasawa.charDivisor_apply_of_height_eq_one hh,
    IsLocalizedModule.length_eq_length_localizedModule (S := X.presheaf.stalk (p : X))
      (U.property.primeIdealOf y).asIdeal.primeCompl (M.germₗ y)]

end AlgebraicGeometry.Scheme.Modules
