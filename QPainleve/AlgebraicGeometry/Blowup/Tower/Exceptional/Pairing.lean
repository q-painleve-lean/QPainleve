/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Tail
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres
import QPainleve.AlgebraicGeometry.Chow.CartierIntersection
import QPainleve.AlgebraicGeometry.IntersectionNumber.Hom

/-!
# Numerical duality for the exceptional twists on a smooth surface

The Euler characteristic of an arbitrary line tensored with the twisted
exceptional sheaf is its intersection with the corresponding total transform.
Thus the calculation is intrinsic to the line class, without a choice of
coordinates on the Picard group of the base.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
  (k : Type u) [Field k] [X.Over (Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

namespace IsRegularPointTower

variable [IsProper (X ↘ Spec (.of k))] (hT : IsRegularPointTower X T)
  [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
  {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)

include hT in
/-- On every total transform at or after the start of the tail, the Euler
pairing of an arbitrary twisted line is its untwisted intersection number. -/
theorem eulerCharBelow_pullback_mul_exceptionalTail_eq_classIntersectionNumber
    (hdim : topologicalKrullDim I.subscheme ≤ 1) {i j : Fin n} (hij : i ≤ j)
    (hj : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass j) (L : LineBundleClass Y) :
    eulerCharBelow k (pullback I.subschemeι (L * T.exceptionalTail i)) 2 =
      Chow.classIntersectionNumber k Y L (T.exceptionalClass j) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← comp_over T.toBase (Spec (.of k))]
    infer_instance
  have hz := hT.eulerCharBelow_pullback_exceptionalTail k hI (hdim.trans_lt (by decide)) hij hj
  rw [← hj, Chow.classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier k hI hdim]
  have ha := intersectionNumber_mul_of_topologicalKrullDim_le_one k hdim I.subschemeι L
    (T.exceptionalTail i)
  simpa only [intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub, hz, zero_sub,
    ← sub_eq_add_neg, sub_left_inj] using ha

/-- Suppose the components have the successive difference classes and the
last total class of a chain of blowups. If intersection minus residue degree
is constant along the chain, the twist has that degree on the last component
and degree zero on the others. The indices may skip blowups away from the chain. -/
theorem intersectionNumber_mul_exceptionalTail_chain
    {m : ℕ} (σ : Fin (m + 1) ↪o Fin n)
    (D : Fin (m + 1) → Y.IdealSheafData) (hD : ∀ l, (D l).IsEffectiveCartier)
    (hstep : ∀ l : Fin m, (mk (hD l.castSucc).toInvertibleSheaf)⁻¹ =
      T.exceptionalClass (σ l.castSucc) / T.exceptionalClass (σ l.succ))
    (hlast : (mk (hD (Fin.last m)).toInvertibleSheaf)⁻¹ = T.exceptionalClass (σ (Fin.last m)))
    (L : LineBundleClass Y) (l : Fin (m + 1))
    {i : Fin n} (hi : i ≤ σ l) {c : ℤ}
    (hl : l = Fin.last m → Chow.classIntersectionNumber k Y L
      (T.exceptionalClass (σ l)) - (hT.centreResidueDegree k (σ l) : ℤ) = c)
    (ha : ∀ j : Fin m, l = j.castSucc →
      Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j.castSucc)) -
        (hT.centreResidueDegree k (σ j.castSucc) : ℤ) =
      Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j.succ)) -
        (hT.centreResidueDegree k (σ j.succ) : ℤ))
    (hd : topologicalKrullDim (D l).subscheme ≤ 1) :
    intersectionNumber k (D l).subschemeι (L * T.exceptionalTail i) =
      if l = Fin.last m then c else 0 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := T.toBase.isProper_over (Spec (.of k))
  rw [intersectionNumber_mul_of_topologicalKrullDim_le_one k hd]
  induction l using Fin.lastCases with
  | last =>
    have ht := hT.intersectionNumber_mul_exceptionalTail k (hD _)
      (hd.trans_lt (by decide)) hi hlast 0
    simp only [map_zero, toMul_zero, one_mul, Prod.snd_zero, Pi.zero_apply] at ht
    rw [← Chow.classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier k (hD _) hd,
      hlast, ht, ite_eq_left rfl, ← hl rfl]
    ring
  | cast j =>
    have he := Chow.classIntersectionNumber_sub_of_div_eq_inv_mk k (hD _) hd (hstep j).symm L
    have ht := hT.intersectionNumber_mul_exceptionalTail_of_div k (hD _)
      (hd.trans_lt (by decide)) hi (hi.trans (σ.monotone j.castSucc_lt_succ.le))
      (σ.strictMono j.castSucc_lt_succ).ne (hstep j) 0
    simp only [map_zero, toMul_zero, one_mul, Prod.snd_zero, Pi.zero_apply] at ht
    rw [← he, ht, ite_eq_right j.castSucc_ne_last]
    linear_combination ha j rfl

end IsRegularPointTower

namespace IsClosedPointTower

variable [IsProper (X ↘ Spec (.of k))] [PerfectField k] [IsIntegral X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  (hT : IsClosedPointTower X T)

include hT

/-- On a smooth proper surface the numerical pairing is realized on
a closed subscheme for every stage of the tower, simultaneously for all
line classes on the final surface. The divisor can be chosen over the
projected centre, even for infinitely near points. -/
theorem exists_exceptional_eulerCharBelow_eq_classIntersectionNumber (i : Fin n) :
    letI : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    ∃ (I : Y.IdealSheafData) (hI : I.IsEffectiveCartier),
      (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i ∧
      (∀ D : X.IdealSheafData, hT.baseCenter i ∈ D.support → D.comap T.toBase ≤ I) ∧
      ∀ L : LineBundleClass Y,
        eulerCharBelow k (pullback I.subschemeι (L * T.exceptionalTail i)) 2 =
          Chow.classIntersectionNumber k Y L (T.exceptionalClass i) := by
  let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsNoetherian X := isNoetherian_of_finiteType f
  obtain ⟨I, hI, hi, hbase, hd⟩ := hT.exists_isEffectiveCartier_exceptionalClass_dim_le_one f i
  refine ⟨I, hI, hi, hbase, ?_⟩
  have h := hT.isRegularPointTower f
  exact h.eulerCharBelow_pullback_mul_exceptionalTail_eq_classIntersectionNumber k hI hd le_rfl hi

end IsClosedPointTower

end TauCeti.AlgebraicGeometry.BlowupTower
