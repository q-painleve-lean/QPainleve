/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Euler
import QPainleve.AlgebraicGeometry.IdealSheaf.ProjectiveCurve
import QPainleve.AlgebraicGeometry.Curves.GenusZero.Degree
import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Incidence

/-! # Rational centres of exceptional flags -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag

variable {X Y : Scheme.{u}} {n m : ℕ} {T : BlowupTower X n Y}
    {σ : Fin (m + 1) ↪o Fin n} {E : Fin (m + 1) → Y.IdealSheafData}
    (h : T.IsExceptionalFlag σ E) (k : Type u) [Field k]
    [Y.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [T.toBase.IsOver (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (ht : IsRegularPointTower X T)

local notation "D " l:arg => residualFactors E l
include h ht

/-- If a residual exceptional divisor is a projective line over the ground field,
the corresponding blowup centre is rational over that field. -/
theorem centreResidueDegree_eq_one_of_iso_projectiveLine
    (j : Fin (m + 1))
    (e : projectiveLine k ≅ (residualFactors E j).subscheme) [e.hom.IsOver (Spec (.of k))] :
    ht.centreResidueDegree k (σ j) = 1 := by
  have := Scheme.IsProjectiveOver.of_isClosedImmersion k e.inv
  have hd : topologicalKrullDim (residualFactors E j).subscheme = 1 :=
    e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  rw [← Nat.cast_eq_one (R := ℤ), ← h.eulerCharBelow_residual_one k ht j hd.le,
    ← eulerCharBelow_pullback_of_isIso e.hom, pullback_one, ← mk_trivial,
    eulerCharBelow_mk, eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k
      (projectiveLine.bijective_baseRingToGlobalSections k).surjective,
    projectiveLine.genus_eq_zero, Nat.cast_zero, sub_zero]

/-- An integral residual curve is a projective line exactly when the
corresponding centre is rational. The inverse total class supplies a class
of degree one, so the genus-zero criterion needs no chosen point. -/
theorem exists_iso_projectiveLine_iff_centreResidueDegree_eq_one (i : Fin (m + 1))
    [IsIntegral (D i).subscheme] (hd : topologicalKrullDim (D i).subscheme ≤ 1) :
    (∃ e : projectiveLine k ≅ (D i).subscheme, e.hom.IsOver (Spec (.of k))) ↔
      ht.centreResidueDegree k (σ i) = 1 := by
  constructor
  · rintro ⟨e, he⟩
    exact h.centreResidueDegree_eq_one_of_iso_projectiveLine k ht i e
  intro hr
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := T.toBase.isProper_over (Spec (.of k))
  have := isProjectiveOver_subscheme_of_topologicalKrullDim_le_one k (D i) hd
  have hχ := h.eulerCharBelow_residual_one k ht i hd
  rw [hr, Nat.cast_one] at hχ
  have : RelativeDimensionLE 1 ((D i).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hd
  have hdeg : (pullback (D i).subschemeι (T.exceptionalClass (σ i))⁻¹).eulerDegree k = 1 := by
    rw [← intersectionNumber_def, intersectionNumber_inv_of_isIntegral,
      h.intersectionNumber_residual_exceptionalClass k ht i i hd,
      ite_eq_right (show i.val + 1 ≠ i.val by omega), ite_eq_left rfl, hr, Nat.cast_one,
      zero_sub, neg_neg]
  obtain ⟨e, he⟩ := Scheme.exists_iso_projectiveLine_of_eulerCharBelow_eq_one_of_eulerDegree_eq_one
    hd hχ _ hdeg
  exact ⟨e.symm, by change e.inv.IsOver _; infer_instance⟩

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
