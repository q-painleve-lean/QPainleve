/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Shift
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.BaseChange
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Twist
import TauCeti.AlgebraicGeometry.Modules.Linear

/-! # The shift on the twisting sheaves of the projective line -/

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

local notation "φ" =>
  _root_.SymmetricAlgebra.gradedMap R (LinearEquiv.toLinearMap (diagonal R q⁻¹))

private theorem irrelevant_le :
    HomogeneousIdeal.irrelevant 𝒜 ≤ HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective φ
    (_root_.SymmetricAlgebra.gradedMap_surjective R _ (diagonal R q⁻¹).surjective)

local notation "hφ" => irrelevant_le R q

private theorem shift_eq_map : σ = Proj.map φ hφ := by
  rw [qShift_def, scalingBy_hom_eq_symmetricAlgebraMapIso_hom, Proj.symmetricAlgebraMapIso_hom]

private theorem coord_one_fixed : φ (coord R 1) = coord R 1 := by
  have he : diagonal R q⁻¹ (Pi.basisFun R (Fin 2) 1) = Pi.basisFun R (Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [← GradedRingHom.coe_toRingHom, _root_.SymmetricAlgebra.gradedMap_toRingHom,
    coord_eq_ι_basisFun]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    _root_.SymmetricAlgebra.map_apply_ι, LinearEquiv.coe_toLinearMap, he]

-- The homogeneous action scales the first coordinate by q⁻¹ and fixes
-- the second one. We normalize its weight on the first frame below.
private def rawShift : (pullback σ).obj L ≅ L :=
  (pullbackCongr (shift_eq_map R q)).app L ≪≫
    Proj.pullbackTwistingSheafIso φ hφ (coord R) (coord_mem R)
      (iSup_basicOpen_coord_eq_top R) n

private theorem rawShift_one :
    (rawShift R q n).hom.app U (qShiftTorusSections R q L e(1)) = e(1) := by
  rw [rawShift, Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom,
    qShiftTorusSections_apply, Scheme.Hom.pullbackSectionsLE_congr,
    Proj.pullbackTwistingSheafIso_hom]
  erw [Scheme.Hom.pullbackSectionsLE_apply, Hom.naturality_apply,
    Proj.pullbackTwistingSheafMap_app_pullbackSections, Proj.twistingSheaf.comap_chartGenerator,
    res_chartGenerator]
  simp only [coord_one_fixed]

/-- Linearization of the shift on the twist by `n[∞]`, normalized to fix
the generator on the chart containing zero. -/
def qShiftTwistingSheafIso : (pullback σ).obj L ≅ L where
  hom := (↑(q ^ n) : R) • (rawShift R q n).hom
  inv := (↑((q ^ n)⁻¹) : R) • (rawShift R q n).inv
  hom_inv_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv,
    one_smul, Iso.hom_inv_id]
  inv_hom_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.inv_mul,
    one_smul, Iso.inv_hom_id]

local notation "F" => Iso.hom (qShiftTwistingSheafIso R q n)
local notation "F₀" => qShiftTorusSections R q L

@[simp] theorem qShiftTwistingSheafIso_hom_app_one :
    (F).app U (F₀ e(1)) = algebraMap R Γ(P, U) ↑(q ^ n) • e(1) := by
  dsimp only [qShiftTwistingSheafIso]
  rw [smul_eq_comp_globalSectionsSmul,
    Hom.comp_app, ConcreteCategory.comp_apply, globalSectionsSmul_app_apply, rawShift_one]
  rw [Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
    Scheme.baseRingToStructurePresheaf_app]
  rfl

private theorem shift_monomial (m : ℤ) (x : Γ(L, U)) :
    (F).app U (F₀ ((T m : R[T;T⁻¹]) • x)) =
      algebraMap R Γ(P, U) ↑(q ^ m) • (T m : R[T;T⁻¹]) • (F).app U (F₀ x) := by
  rw [map_smulₛₗ]
  change (F).app U ((rescaleEquiv q (T m)) • F₀ x) = _
  rw [rescaleEquiv_apply, rescale_T, laurentModuleAt_smul R _ 0,
    laurentModuleAt_smul R _ 0, map_mul, C_eq_algebraMap, AlgEquiv.commutes,
    Hom.app_smul, mul_smul]

@[simp] theorem qShiftTwistingSheafIso_hom_app_zero :
    (F).app U (F₀ e(0)) = e(0) := by
  have h := qShiftTwistingSheafIso_hom_app_one R q n
  have he : e(1) = (T n : R[T;T⁻¹]) • e(0) := by
    rw [laurentModule_T_smul, chartGenerator_one_eq_smul_chartGenerator_zero R n inf_le_left]
    rfl
  rw [he, shift_monomial, laurentModule_T_smul, laurentModule_T_smul] at h
  exact (MulAction.injective (affineCoordinateUnit R (V := U) inf_le_left inf_le_right ^ n))
    ((IsUnit.smul_left_cancel (Units.isUnit (q ^ n) |>.map (algebraMap R Γ(P, U)))).mp h)

local notation "g(" i ")" => chartGenerator n (coord R i) (coord_mem R i) D(i) le_rfl

/-- On the two full charts the weights of the standard generators are
`1` and `q ^ n`, including for negative twists. -/
@[simp] theorem qShiftTwistingSheafIso_hom_app_generator (i : Fin 2) :
    (F).app D(i) ((σ).pullbackSectionsLE L D(i) D(i)
      (qShift_preimage_basicOpen_coord R q i).ge g(i)) =
      algebraMap R Γ(P, D(i)) (if i = 0 then 1 else ↑(q ^ n)) • g(i) := by
  apply injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R
    (Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance) i
  rw [← Hom.naturality_apply, ← qShiftTorusSections_restrict, res_chartGenerator,
    Scheme.Modules.map_smul, Scheme.presheaf_map_algebraMap, res_chartGenerator]
  fin_cases i
  · rw [ite_eq_left (by rfl), map_one, one_smul]
    exact qShiftTwistingSheafIso_hom_app_zero R q n
  · exact qShiftTwistingSheafIso_hom_app_one R q n

/-- The inverse carries the normalized frame to its shifted pullback. -/
@[simp] theorem qShiftTwistingSheafIso_inv_app_zero :
    (qShiftTwistingSheafIso R q n).inv.app U e(0) = F₀ e(0) := by
  conv_lhs => rw [← qShiftTwistingSheafIso_hom_app_zero R q n]
  rw [Iso.modules_hom_inv_id_app_apply]

/-- Pullback of a section of the twist in the standard frame at zero
is substitution in its Laurent coefficient. -/
@[simp↓] theorem qShiftTwistingSheafIso_hom_app_laurent (p : R[T;T⁻¹]) :
    (F).app U (F₀ (p • e(0))) = rescale R q p • e(0) := by
  rw [map_smulₛₗ]
  change (F).app U ((rescaleEquiv q p) • F₀ e(0)) = _
  rw [rescaleEquiv_apply, laurentModuleAt_smul R _ 0, Hom.app_smul,
    qShiftTwistingSheafIso_hom_app_zero, laurentModuleAt_smul R _ 0]

/-- The normalized frame at zero characterizes the linearization. -/
theorem eq_qShiftTwistingSheafIso_iff (d : (pullback σ).obj L ≅ L) :
    d = qShiftTwistingSheafIso R q n ↔ d.hom.app U (F₀ e(0)) = e(0) :=
  ⟨fun h ↦ h.symm ▸ qShiftTwistingSheafIso_hom_app_zero R q n, fun h ↦
    iso_eq_of_app_eq_chartGenerator R n 0 _ h (qShiftTwistingSheafIso_hom_app_zero R q n)⟩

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
