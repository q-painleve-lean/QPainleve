/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Order
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Basic

/-! # Factoring total exceptional ideals at nested boundary centers

Along any ordered list of blowups at the same original Cartier center, each
total transform is a sum of the remaining residual divisors. Only the last
factor can meet the final boundary. No reducedness of the centers or adjacency
of the selected stages is required.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X : Scheme.{u}} {n m : ℕ} (σ : Fin (m + 1) ↪o Fin n)
    {B : Scheme.{u}} (i : B ⟶ X) [IsClosedImmersion i]
    (J : Fin n → {I : B.IdealSheafData // I.IsEffectiveCartier})

/-- The actual total transforms of a nested list of centres form an exceptional flag. -/
theorem isExceptionalFlag_totalExceptional_alongBoundary
    (hm : Monotone fun l ↦ (J (σ l)).val) :
    let T := (alongBoundary i J).2.toTower
    T.IsExceptionalFlag σ (fun l ↦ (T.totalExceptional (σ l)).val) := by
  let T := (alongBoundary i J).2.toTower
  refine ⟨fun l ↦ (T.totalExceptional (σ l)).property, monotone_iff_forall_lt.mpr ?_,
    fun l ↦ (LineBundleClass.inv_mk _).trans (T.mk_dual_totalExceptional (σ l))⟩
  exact fun _ _ h ↦ totalExceptional_le_alongBoundary i J (σ.strictMono h) (hm h.le)

/-- Nested boundary centers admit a flag whose residual factors restrict
to the corresponding residual factors of the centers. -/
theorem exists_isExceptionalFlag_alongBoundary_of_monotone
    (hm : Monotone fun l ↦ (J (σ l)).val) :
    let M := alongBoundary i J
    ∃ E : Fin (m + 1) → M.1.IdealSheafData,
      M.2.toTower.IsExceptionalFlag σ E ∧
      (∀ l, (E l).comap M.2.boundaryι = (J (σ l)).val) ∧
      ∀ l, (residualFactors E l).comap M.2.boundaryι =
        residualFactors (fun j ↦ (J (σ j)).val) l := by
  let E := fun l ↦ ((alongBoundary i J).2.toTower.totalExceptional (σ l)).val
  have H := isExceptionalFlag_totalExceptional_alongBoundary σ i J hm
  have hres : ∀ l, (E l).comap (alongBoundary i J).2.boundaryι = (J (σ l)).val :=
    fun l ↦ comap_totalExceptional_alongBoundary i J _
  refine ⟨E, H, hres, fun l ↦ ?_⟩
  have hp (j : Fin m) : ((E j.succ).comap (alongBoundary i J).2.boundaryι).IsEffectiveCartier := by
    rw [hres]
    exact (J _).property
  rw [comap_residualFactors H.mono (fun j ↦ (H.cartier j.succ).locallyPrincipal) _ hp, funext hres]

/-- Repeated centers admit a simultaneous exceptional flag. Every residual
factor before the last is disjoint from the boundary, whereas the last
one cuts out the original center scheme-theoretically. -/
theorem exists_isExceptionalFlag_alongBoundary
    (he : ∀ l, (J (σ l)).val = (J (σ 0)).val) :
    let M := alongBoundary i J
    ∃ E : Fin (m + 1) → M.1.IdealSheafData,
      M.2.toTower.IsExceptionalFlag σ E ∧
      (∀ l, (E l).comap M.2.boundaryι = (J (σ 0)).val) ∧
      ∀ l : Fin m, (residualFactors E l.castSucc).comap M.2.boundaryι = ⊤ := by
  obtain ⟨E, h, hres, hfactor⟩ := exists_isExceptionalFlag_alongBoundary_of_monotone σ i J
    (fun a b _ ↦ ((he a).trans (he b).symm).le)
  refine ⟨E, h, fun l ↦ (hres l).trans (he l), fun l ↦ ?_⟩
  rw [hfactor, residualFactors_castSucc, he l.castSucc, he l.succ, colon_self]

end TauCeti.AlgebraicGeometry.BlowupTower
