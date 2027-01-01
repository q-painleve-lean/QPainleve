/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Shift.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.BaseChange
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Twist

/-! # Composition and base change of normalized shifts -/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules Proj.twistingSheaf

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R] (q : Rˣ) (n : ℤ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "L" => Proj.twistingSheaf 𝒜 n
local notation "σ" => Iso.hom (qShift R q)
local notation "e(" i ")" =>
  chartGenerator n (coord R i) (coord_mem R i) U (inf_basicOpen_coord_le R i)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

local notation "F₀" => qShiftTorusSections R q L

/-- The shift by one is the canonical pullback identification. -/
theorem qShiftTwistingSheafIso_one :
    qShiftTwistingSheafIso R 1 n =
      (pullbackCongr (congrArg Iso.hom (qShift_one R))).app L ≪≫ (pullbackId P).app L := by
  symm
  rw [eq_qShiftTwistingSheafIso_iff, Iso.trans_hom, Hom.comp_app,
    ConcreteCategory.comp_apply, Iso.app_hom, Iso.app_hom, qShiftTorusSections_apply,
    Scheme.Hom.pullbackSectionsLE_congr]
  exact (congrArg _ (Scheme.Hom.pullbackSectionsLE_self (𝟙 P) L U e(0))).trans
    (Scheme.Hom.pullbackSections_id L U e(0))

/-- The normalized identifications compose in pullback order. -/
theorem qShiftTwistingSheafIso_mul (r : Rˣ) :
    (pullback (qShift R r).hom).mapIso (qShiftTwistingSheafIso R q n) ≪≫
      qShiftTwistingSheafIso R r n =
    (pullbackComp (qShift R r).hom σ).app L ≪≫
      (pullbackCongr (congrArg Iso.hom (qShift_mul R q r)).symm).app L ≪≫
        qShiftTwistingSheafIso R (q * r) n := by
  apply iso_eq_of_app_eq_chartGenerator R n 0
    (qShiftTorusSections R r _ (F₀ e(0)))
  · rw [Iso.trans_hom, Functor.mapIso_hom, Hom.comp_app, ConcreteCategory.comp_apply,
      qShiftTorusSections_naturality, qShiftTwistingSheafIso_hom_app_zero,
      qShiftTwistingSheafIso_hom_app_zero]
  · simp only [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom,
      qShiftTorusSections_apply]
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr,
      ← qShiftTorusSections_apply, qShiftTwistingSheafIso_hom_app_zero]

variable (S : Type u) [CommRing S] [Algebra R S]

local notation "πₛ" => baseChangeProjection R S
local notation "𝒜ₛ" => TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
local notation "Uₛ" => Proj.basicOpen 𝒜ₛ (coord S 0) ⊓ Proj.basicOpen 𝒜ₛ (coord S 1)
local notation "hπ" => Eq.ge (baseChangeProjection_preimage_inf_basicOpen_coord (R := R) S)
local notation "B" => pullbackBaseChangeProjectionTwistingSheafIso R S n
local notation "qₛ" => Units.map (RingHom.toMonoidHom (algebraMap R S)) q

/-- Pullback along any scalar extension intertwines the normalized shifts,
including over nonreduced rings. -/
theorem pullback_qShiftTwistingSheafIso :
    (pullback πₛ).mapIso (qShiftTwistingSheafIso R q n) ≪≫ B =
    (pullbackCompIsoOfCommSq (CommSq.mk (baseChangeProjection_comp_qShift R S q))).app L ≪≫
      (pullback (qShift S qₛ).hom).mapIso B ≪≫ qShiftTwistingSheafIso S qₛ n := by
  apply iso_eq_of_app_eq_chartGenerator S n 0
    ((πₛ).pullbackSectionsLE _ U Uₛ hπ (F₀ e(0)))
  · rw [Iso.trans_hom, Functor.mapIso_hom, Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Hom.pullbackSectionsLE_naturality, qShiftTwistingSheafIso_hom_app_zero,
      pullbackBaseChangeProjectionTwistingSheafIso_hom_app_torus]
  · simp only [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom,
      Functor.mapIso_hom, qShiftTorusSections_apply]
    rw [pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE _ L U U _ Uₛ hπ Uₛ hπ
        (qShift_preimage_inf_basicOpen_coord S qₛ).ge,
      Scheme.Hom.pullbackSectionsLE_naturality,
      pullbackBaseChangeProjectionTwistingSheafIso_hom_app_torus,
      ← qShiftTorusSections_apply, qShiftTwistingSheafIso_hom_app_zero]

end TauCeti.AlgebraicGeometry.projectiveLine
