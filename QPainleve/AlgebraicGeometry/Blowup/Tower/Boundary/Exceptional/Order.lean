/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Total
public import QPainleve.AlgebraicGeometry.Blowup.Boundary
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.LineBundleClass
import QPainleve.AlgebraicGeometry.CartierDivisor.Comparison

/-!
# Ordering total exceptional divisors over nested boundary centers

At each stage the total transform of an earlier exceptional divisor cuts
out its original center on the boundary. If the next center is contained
in that cut, its exceptional divisor is a subdivisor of the earlier total
transform. This works for arbitrary Cartier centers on a fixed boundary.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData LineBundleClass

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

universe u

variable {D X : Scheme.{u}} (i : D ⟶ X) [IsClosedImmersion i] {n : ℕ}
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier})

/-- Every total transform cuts out its original centre on the final boundary. -/
@[simp] theorem comap_totalExceptional_alongBoundary (j : Fin n) :
    let M := alongBoundary i J
    (M.2.toTower.totalExceptional j).val.comap M.2.boundaryι = (J j).val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [alongBoundary_succ]
    let T := (alongBoundary i (fun j ↦ J j.castSucc)).2
    let C := J (Fin.last n)
    induction j using Fin.lastCases with
    | last =>
      simp only [WithBoundary.toTower_snoc, totalExceptional_snoc_last]
      exact T.comap_exceptional_boundaryι_snoc C.val C.property
    | cast j =>
      simp only [WithBoundary.toTower_snoc, totalExceptional_snoc_castSucc,
        ← comap_comp, WithBoundary.boundaryι_snoc_blowupToBase]
      exact ih (fun l ↦ J l.castSucc) j

/-- At nested boundary centres the total transform ideals retain their order. -/
theorem totalExceptional_le_alongBoundary {a b : Fin n} (hab : a < b)
    (h : (J a).val ≤ (J b).val) :
    let T := (alongBoundary i J).2.toTower
    (T.totalExceptional a).val ≤ (T.totalExceptional b).val := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    rw [alongBoundary_succ]
    let T := (alongBoundary i (fun j ↦ J j.castSucc)).2
    let I := (J (Fin.last n)).val.map T.boundaryι
    induction a using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last b) hab).elim
    | cast k =>
      induction b using Fin.lastCases with
      | last =>
        simp only [WithBoundary.toTower_snoc, totalExceptional_snoc_castSucc,
          totalExceptional_snoc_last]
        exact comap_mono I.blowupToBase (le_map_iff_comap_le.mpr
          ((comap_totalExceptional_alongBoundary i (fun j ↦ J j.castSucc) k).le.trans h))
      | cast l =>
        simp only [WithBoundary.toTower_snoc, totalExceptional_snoc_castSucc]
        exact comap_mono I.blowupToBase (ih (fun j ↦ J j.castSucc)
          (Fin.castSucc_lt_castSucc_iff.mp hab) h)

/-- The earlier total exceptional class minus the later one is effective
for nested boundary centers. In particular this applies at a repeated point. -/
theorem sub_exceptionalClass_mem_effectiveClasses_alongBoundary
    [IsIntegral (alongBoundary i J).1] {a b : Fin n}
    (hab : a < b) (h : (J a).val ≤ (J b).val) :
    Additive.ofMul ((alongBoundary i J).2.toTower.exceptionalClass a) -
      Additive.ofMul ((alongBoundary i J).2.toTower.exceptionalClass b) ∈
        (alongBoundary i J).1.effectiveClasses := by
  let E := (alongBoundary i J).2.toTower.totalExceptional
  have ho : (E a).val ≤ (E b).val := totalExceptional_le_alongBoundary i J hab h
  have he := ((E a).property.le_iff_isEffective_sub (E b).property).mp ho
  have hs := Scheme.ofMul_toLineBundleClass_mem_effectiveClasses he
  rw [← Scheme.CartierDivisor.toLineBundleClassHom_apply, map_sub,
    Scheme.CartierDivisor.toLineBundleClassHom_apply,
    Scheme.CartierDivisor.toLineBundleClassHom_apply,
    (E a).property.toLineBundleClass_toCartierDivisor,
    (E b).property.toLineBundleClass_toCartierDivisor,
    inv_mk, inv_mk, mk_dual_totalExceptional, mk_dual_totalExceptional] at hs
  exact hs

end TauCeti.AlgebraicGeometry.BlowupTower
