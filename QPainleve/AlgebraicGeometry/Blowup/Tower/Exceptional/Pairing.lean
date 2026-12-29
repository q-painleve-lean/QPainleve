/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Tail
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres
import QPainleve.AlgebraicGeometry.Blowup.Tower.Intersection
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension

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

local notation "Pic" Z:arg => Additive (LineBundleClass Z)

local notation "f" => (X ↘ Spec (CommRingCat.of k))

namespace IsRegularPointTower

variable [IsProper (X ↘ Spec (.of k))] (hT : IsRegularPointTower X T)
  [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
  {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
  (hdim : topologicalKrullDim I.subscheme < 2)

include hT hdim in
/-- The Euler pairing of a marked line with the twisted total transform
agrees with its exceptional intersection number over any field. -/
theorem eulerCharBelow_pullback_mul_exceptionalTail_eq_classIntersectionNumber
    {i : Fin n} (hi : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i)
    (a : Pic X × (Fin n → ℤ)) :
    eulerCharBelow k (pullback I.subschemeι ((T.picardHom a).toMul * T.exceptionalTail i)) 2 =
      Chow.classIntersectionNumber k Y (T.picardHom a).toMul (T.exceptionalClass i) := by
  rw [hT.eulerCharBelow_pullback_mul_exceptionalTail k hI hdim le_rfl hi]
  exact (hT.classIntersectionNumber_picardHom_exceptionalClass k a i).symm

/-- Suppose the components have the successive difference classes and the
last total class of a chain of blowups. If intersection minus residue degree
is constant along the chain, the twist has that degree on the last component
and degree zero on the others. The indices may skip blowups away from the chain. -/
theorem intersectionNumber_mul_exceptionalTail_chain
    {m : ℕ} (σ : Fin (m + 1) ↪o Fin n)
    (D : Fin (m + 1) → Y.IdealSheafData) (hD : ∀ l, (D l).IsEffectiveCartier)
    (hd : ∀ l, topologicalKrullDim (D l).subscheme < 2)
    (hstep : ∀ l : Fin m, (mk (hD l.castSucc).toInvertibleSheaf)⁻¹ =
      T.exceptionalClass (σ l.castSucc) / T.exceptionalClass (σ l.succ))
    (hlast : (mk (hD (Fin.last m)).toInvertibleSheaf)⁻¹ = T.exceptionalClass (σ (Fin.last m)))
    (a : Pic X × (Fin n → ℤ)) {c : ℤ}
    (ha : ∀ l, Chow.classIntersectionNumber k Y (T.picardHom a).toMul
      (T.exceptionalClass (σ l)) - (hT.centreResidueDegree k (σ l) : ℤ) = c)
    (l : Fin (m + 1)) :
    intersectionNumber k (D l).subschemeι ((T.picardHom a).toMul * T.exceptionalTail (σ 0)) =
      if l = Fin.last m then c else 0 := by
  have hw (j : Fin (m + 1)) : (hT.centreResidueDegree k (σ j) : ℤ) * (-a.2 (σ j) - 1) = c := by
    rw [← ha j, hT.classIntersectionNumber_picardHom_exceptionalClass k a]
    ring
  induction l using Fin.lastCases with
  | last =>
    rw [ite_eq_left rfl, hT.intersectionNumber_mul_exceptionalTail k (hD _) (hd _)
      (σ.monotone (Fin.zero_le _)) hlast, hw]
  | cast l =>
    rw [ite_eq_right l.castSucc_ne_last, hT.intersectionNumber_mul_exceptionalTail_of_div k
      (hD _) (hd _) (σ.monotone (Fin.zero_le _)) (σ.monotone (Fin.zero_le _))
      (σ.strictMono l.castSucc_lt_succ).ne (hstep l), hw, hw, sub_self]

end IsRegularPointTower

namespace IsClosedPointTower

/-- Each total exceptional class has a Cartier representative of dimension at most one
over the projected centre. -/
theorem exists_isEffectiveCartier_exceptionalClass_dim_le_one
    {F : Type u} [Field F] [PerfectField F] [IsIntegral X] [IsNoetherian X]
    (hT : IsClosedPointTower X T) (π : X ⟶ Spec (.of F))
    [SmoothOfRelativeDimension 2 π] (i : Fin n) :
    ∃ (I : Y.IdealSheafData) (hI : I.IsEffectiveCartier),
      (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i ∧
      (∀ D : X.IdealSheafData, hT.baseCenter i ∈ D.support → D.comap T.toBase ≤ I) ∧
      topologicalKrullDim I.subscheme ≤ 1 := by
  obtain ⟨I, hI, hi, hbase⟩ := hT.exists_isEffectiveCartier_exceptionalClass π i
  have : IsIntegral Y := hT.isIntegral π
  have : SmoothOfRelativeDimension 2 (T.toBase ≫ π) := hT.smoothOfRelativeDimension π
  have hY := topologicalKrullDim_eq_of_smoothOfRelativeDimension (T.toBase ≫ π) (n := 2)
  exact ⟨I, hI, hi, hbase, hI.topologicalKrullDim_subscheme_le (d := 1) hY.le⟩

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
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← comp_over T.toBase (Spec (.of k))]
    infer_instance
  obtain ⟨I, hI, hi, hbase, hd⟩ := hT.exists_isEffectiveCartier_exceptionalClass_dim_le_one f i
  have hdim : topologicalKrullDim I.subscheme < 2 := hd.trans_lt (by decide)
  refine ⟨I, hI, hi, hbase, fun L ↦ ?_⟩
  have h := hT.isRegularPointTower f
  obtain ⟨a, ha⟩ := (hT.bijective_picardHom f).surjective (Additive.ofMul L)
  simpa only [ha, toMul_ofMul] using
    h.eulerCharBelow_pullback_mul_exceptionalTail_eq_classIntersectionNumber k hI hdim hi a

end IsClosedPointTower

end TauCeti.AlgebraicGeometry.BlowupTower
