/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Map
public import QPainleve.Geometry.Toric.BaseChange.Translation

import QPainleve.Geometry.Toric.Fan.Boundary.Ray.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-!
# Torus translation on the relative toric boundary

On an affine chart the translation multiplies every coefficient by a unit.
It preserves each ray ideal and hence every labeled stratum, even when the
coefficient ring has nilpotents. The boundary action commutes with arbitrary
coefficient changes via the cartesian square of the boundary immersions.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra Multiplicative
open Scheme.IdealSheafData

universe u

namespace TauCeti.Toric

namespace Fan

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

local notation "Chars" => (Multiplicative (N →+ ℤ) →* Rˣ)

/-- The closed toric ray divisor, with its full scheme structure, is fixed by
every torus translation over the base ring. -/
@[simp]
theorem comap_rayIdealSheaf_torusTranslationIso_hom (χ : Chars) (ρ : Φ.Ray) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.torusTranslationIso R χ).hom = Φ.rayIdealSheaf R ρ := by
  apply Φ.idealSheaf_ext_of_comap_affineChartι R
  intro σ
  rw [← comap_comp, affineChartι_comp_torusTranslationIso_hom, comap_comp]
  by_cases h : ρ.toCone ≤ σ
  · rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ h, comap_ofIdealSpec,
      CommRingCat.hom_ofHom]
    rw [rayChartIdeal_map_charTwist]
  rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ h, comap_top]

/-- Torus translations preserve every intersection of labeled ray divisors. -/
@[simp]
theorem comap_boundaryStratum_torusTranslationIso_hom (χ : Chars) (J : Finset Φ.Ray) :
    (Φ.boundaryStratum R J).comap (Φ.torusTranslationIso R χ).hom =
      Φ.boundaryStratum R J := by
  rw [Φ.comap_boundaryStratum, Φ.boundaryStratum_def]
  simp only [comap_rayIdealSheaf_torusTranslationIso_hom]

/-- Translation preserves the scheme-theoretic boundary over any coefficient ring. -/
@[simp]
theorem comap_boundaryIdeal_torusTranslation_hom (χ : Chars) :
    (Φ.boundaryIdealSheaf R).comap (Φ.torusTranslationIso R χ).hom = Φ.boundaryIdealSheaf R := by
  rw [Φ.boundaryIdealSheaf_def, comap_iInf_of_isOpenImmersion]
  simp only [comap_rayIdealSheaf_torusTranslationIso_hom]

local notation "boundary" => Φ.boundaryIdealSheaf R

private theorem boundaryIdeal_le_map_torusTranslation_hom (χ : Chars) :
    boundary ≤ (boundary).map (Φ.torusTranslationIso R χ).hom :=
  le_map_iff_comap_le.mpr (comap_boundaryIdeal_torusTranslation_hom R χ).le

/-- The restriction of torus translation to the scheme-theoretic toric boundary. -/
def boundaryTranslation (χ : Chars) : (boundary).subscheme ≅ (boundary).subscheme := by
  let t := (Φ.torusTranslationIso R χ).hom
  let g := subschemeMap boundary boundary t (boundaryIdeal_le_map_torusTranslation_hom R χ)
  have hs : IsPullback (boundary).subschemeι g t (boundary).subschemeι :=
    isPullback_of_isClosedImmersion (boundary).subschemeι (boundary).subschemeι g t
      (subschemeMap_subschemeι _ _ _ _).symm
      (by simp [t])
  have := hs.isIso_snd_of_isIso
  exact asIso g

/-- Boundary translation agrees with the ambient translation under the closed immersion. -/
@[reassoc, simp]
theorem boundaryTranslation_hom_subschemeι (χ : Chars) :
    (boundaryTranslation R (Φ := Φ) χ).hom ≫ (boundary).subschemeι =
      (boundary).subschemeι ≫ (Φ.torusTranslationIso R χ).hom :=
  subschemeMap_subschemeι _ _ _ (boundaryIdeal_le_map_torusTranslation_hom R χ)

/-- The boundary translation is an isomorphism over the coefficient ring. -/
instance isOver_boundaryTranslation_hom (χ : Chars) :
    (boundaryTranslation R (Φ := Φ) χ).hom.IsOver (Spec (.of R)) := ⟨by
  rw [(boundary).over_eq_subschemeι_comp, boundaryTranslation_hom_subschemeι_assoc, comp_over]⟩

/-- Unit translation restricts to the identity of the boundary. -/
@[simp]
theorem boundaryTranslation_one :
    boundaryTranslation R (Φ := Φ) (1 : Chars) = Iso.refl (boundary).subscheme := by
  apply Iso.ext
  apply (cancel_mono (boundary).subschemeι).mp
  simp

/-- Boundary translations compose by multiplying the translating characters. -/
theorem boundaryTranslation_trans (χ ψ : Chars) :
    boundaryTranslation R (Φ := Φ) χ ≪≫ boundaryTranslation R ψ =
      boundaryTranslation R (χ * ψ) := by
  apply Iso.ext
  apply (cancel_mono (boundary).subschemeι).mp
  simpa only [Iso.trans_hom, Category.assoc, boundaryTranslation_hom_subschemeι,
    boundaryTranslation_hom_subschemeι_assoc] using
    congrArg (fun g : Φ.finiteFanScheme R ≅ Φ.finiteFanScheme R ↦
      (boundary).subschemeι ≫ g.hom) (Φ.torusTranslationIso_trans R χ ψ)

/-- The inverse boundary translation comes from the inverse character. -/
@[simp]
theorem boundaryTranslation_symm (χ : Chars) :
    (boundaryTranslation R (Φ := Φ) χ).symm = boundaryTranslation R χ⁻¹ := by
  apply Iso.ext
  apply (cancel_mono (boundary).subschemeι).mp
  apply (cancel_epi (boundaryTranslation R (Φ := Φ) χ).hom).mp
  rw [Iso.symm_hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← Iso.trans_hom,
    boundaryTranslation_trans, (mul_inv_cancel χ : χ * χ⁻¹ = 1), boundaryTranslation_one,
    Iso.refl_hom,
    Category.id_comp]

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The boundary translations are compatible with any change of the coefficient ring. -/
@[reassoc]
theorem boundaryTranslation_hom_comp_boundaryMap (χ : Chars) :
    (boundaryTranslation S (Φ := Φ) ((Units.map (algebraMap R S).toMonoidHom).comp χ)).hom ≫
        boundaryMap R S = boundaryMap R S ≫ (boundaryTranslation R χ).hom := by
  apply (cancel_mono (boundary).subschemeι).mp
  rw [Category.assoc, boundaryMap_subschemeι, boundaryTranslation_hom_subschemeι_assoc,
    torusTranslationIso_hom_comp_finiteFanSchemeMap, Category.assoc,
    boundaryTranslation_hom_subschemeι, boundaryMap_subschemeι_assoc]

end Fan

end TauCeti.Toric
