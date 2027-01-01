/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Evaluation.Contraction
public import QPainleve.Geometry.Toric.Algebraic.Surface.TorusAction.Contraction

import QPainleve.AlgebraicGeometry.RationalMap.Composition.Basic
import QPainleve.AlgebraicGeometry.RationalMap.FunctionField
import QPainleve.Geometry.Toric.Algebraic.BaseChange.FunctionField

/-!
# Comparing fixed-center X evaluations on contracted toric models

The Laurent-coordinate evaluation descends from the ordered internal blowups along a
modification. Equality of such rational evaluations identifies the difference between two
isomorphisms as a torus translation when the target charges have finite index. The comparison
uses the generic maps to the X torus, which need not be dominant.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.AlgebraicGeometry TauCeti.LaurentRing

namespace TauCeti.Toric.Fan

variable (k : Type) [Field k] [IsAlgClosed k]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  {n : ℕ} (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)

local notation "S" => Spec (CommRingCat.of k)
local notation "L" => LaurentRing k (Fin n)
local notation "center" a:arg => (fun j : Fin n ↦ a (ofAdd (Pi.single j 1)))
local notation "T" a:arg => WithBoundary.toTower (Sigma.snd (internalBlowupTower k b s (center a)))
local notation "π" a:arg => toBase (T a)
local notation "ι" a:arg => WithBoundary.boundaryι
  (Sigma.snd (internalBlowupTower k b s (center a)))
local notation "m" j:arg => ofAdd (LinearMap.toAddMonoidHom
  (b.detDualEquiv (Ray.primitiveGenerator (s j))))

variable {X : Scheme} [IsIntegral X]

variable (c d : Multiplicative (Fin n → ℤ) →* kˣ) (hΦ : Φ.IsRegular)
  {X' : Scheme} [IsIntegral X']
variable (p : (internalBlowupTower k b s (fun j : Fin n ↦ c (ofAdd (Pi.single j 1)))).1 ⟶ X)
  [IsModification p]
  (q : (internalBlowupTower k b s (fun j : Fin n ↦ d (ofAdd (Pi.single j 1)))).1 ⟶ X')
  [IsModification q]

variable {D : X.IdealSheafData} {D' : X'.IdealSheafData}
  [X.Over (Spec (.of k))] [X'.Over (Spec (.of k))] [IsSeparated (X' ↘ Spec (.of k))]

section

variable (e : X ≅ X') [e.hom.IsOver (Spec (.of k))]

/-- If a specified isomorphism of contractions identifies the fixed-center
evaluations, it lifts to an ordered torus translation with a unique character.
The charge sublattice has finite index. -/
theorem existsUnique_contractedToricTranslation_of_comp_contractedXEvaluation_eq
    (hindex : (rayChargeMap s).range.toAddSubgroup.index ≠ 0)
    (hc : p ≫ (X ↘ S) = π c ≫ Φ.finiteFanSchemeToSpec k)
    (hd : q ≫ (X' ↘ S) = π d ≫ Φ.finiteFanSchemeToSpec k)
    (heval : e.hom.toRationalMap.comp (contractedXEvaluation k b s d hΦ q) =
      contractedXEvaluation k b s c hΦ p) :
    Nonempty (Unique (ContractedToricTranslation k b s p q e)) := by
  apply existsUnique_contractedToricTranslation_of_eq_scaled_characters k b s (center c) (center d)
    hΦ hindex e hc hd
  dsimp only
  have := isIntegral_internalBlowupTower k b s (center c) hΦ
  have := isIntegral_internalBlowupTower k b s (center d) hΦ
  have := isModification_internalBlowupTower_toBase k b s (center c) hΦ
  have := isModification_internalBlowupTower_toBase k b s (center d) hΦ
  have := IsModification.isIso_functionFieldMap p
  have := IsModification.isIso_functionFieldMap q
  have h := congrArg Scheme.RationalMap.fromFunctionField heval
  simp only [Scheme.RationalMap.fromFunctionField_comp,
    Scheme.Hom.functionFieldMap_toRationalMap, fromFunctionField_contractedXEvaluation,
    ← Spec.map_comp, Spec.map_inj] at h
  intro j
  simpa only [Category.assoc, CommRingCat.comp_apply, CommRingCat.hom_comp,
    RingHom.comp_apply, CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    xEval_X] using ConcreteCategory.congr_hom h (LaurentRing.X j : L)

end

/-- Two isomorphisms over the coefficient field from the same scheme into contractions of the
same ordered toric presentation have the same boundary pullback and marked Picard action if their
fixed-center rational evaluations agree and the target charge lattice has finite index.
The Picard comparison identifies a class on each target by the ordered coordinates
of its pullback to the corresponding internal blowup model. -/
theorem comap_boundary_and_pullback_eq_of_equal_contractedXEvaluation
    {W : Scheme} [W.Over S]
    (f : W ≅ X) (g : W ≅ X') [f.hom.IsOver S] [g.hom.IsOver S]
    (hindex : (rayChargeMap s).range.toAddSubgroup.index ≠ 0)
    (hc : p ≫ (X ↘ S) = π c ≫ Φ.finiteFanSchemeToSpec k)
    (hd : q ≫ (X' ↘ S) = π d ≫ Φ.finiteFanSchemeToSpec k)
    (hD : (D.comap p).support = (ι c).ker.support)
    (hD' : (D'.comap q).support = (ι d).ker.support)
    [IsReduced D.subscheme] [IsReduced D'.subscheme]
    (heval :
      letI := IsIntegral.of_isIso f.inv
      f.hom.toRationalMap.comp (contractedXEvaluation k b s c hΦ p) =
        g.hom.toRationalMap.comp (contractedXEvaluation k b s d hΦ q))
    (hinj : Function.Injective (LineBundleClass.pullback p)) :
    D.comap f.hom = D'.comap g.hom ∧
      ∀ (a : LineBundleClass X) (a' : LineBundleClass X'),
        LineBundleClass.pullback f.hom a = LineBundleClass.pullback g.hom a' ↔
          (internalBlowupPicardMarking k b s (center c) hΦ).symm
              (Additive.ofMul (LineBundleClass.pullback p a)) =
            (internalBlowupPicardMarking k b s (center d) hΦ).symm
              (Additive.ofMul (LineBundleClass.pullback q a')) := by
  have := IsIntegral.of_isIso f.inv
  let e := f.symm ≪≫ g
  have hfg : f.hom ≫ e.hom = g.hom := by simp [e]
  have : e.hom.IsOver S := inferInstanceAs ((f.inv ≫ g.hom).IsOver S)
  have he : e.hom.toRationalMap.comp (contractedXEvaluation k b s d hΦ q) =
      contractedXEvaluation k b s c hΦ p := by
    apply Scheme.RationalMap.comp_left_injective f.hom.toRationalMap
    dsimp only
    simpa only [← Scheme.RationalMap.comp_assoc, Scheme.RationalMap.comp_toRationalMap,
      Scheme.Hom.toRationalMap_compHom, hfg] using heval.symm
  obtain ⟨lift⟩ :=
    existsUnique_contractedToricTranslation_of_comp_contractedXEvaluation_eq k
      b s c d hΦ p q e hindex hc hd he
  let t := lift.default
  refine ⟨by rw [← hfg, Scheme.IdealSheafData.comap_comp, t.comap_boundary k hD hD'],
    fun a a' ↦ ?_⟩
  rw [← hfg, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullbackEquiv_apply,
    ← LineBundleClass.pullbackEquiv_apply, (LineBundleClass.pullbackEquiv f).injective.eq_iff,
    ← t.pullback_marking k hΦ a']
  exact ((internalBlowupPicardMarking k b s (center c) hΦ).symm.injective.comp
    (Additive.ofMul.injective.comp hinj)).eq_iff.symm

end TauCeti.Toric.Fan
