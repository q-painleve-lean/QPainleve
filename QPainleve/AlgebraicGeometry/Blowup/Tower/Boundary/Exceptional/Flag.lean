/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Order
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Basic

/-! # Factoring total exceptional ideals at repeated boundary centers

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
  obtain ⟨F, hf, hc, ho⟩ := exists_ordered_exceptional_ideals_alongBoundary i J
  let E := fun l ↦ (F (σ l)).val
  have hE : ∀ l, (E l).IsEffectiveCartier := fun l ↦ (F (σ l)).property
  have hm : Monotone E := by
    intro a b hab
    obtain rfl | h := hab.eq_or_lt
    · exact le_rfl
    exact ho _ _ (σ.strictMono h) ((he a).trans (he b).symm).le
  have hres : ∀ l, (E l).comap (alongBoundary i J).2.boundaryι = (J (σ 0)).val :=
    fun l ↦ (hf _).trans (he l)
  refine ⟨E, ⟨hE, hm, fun l ↦ hc (σ l)⟩, hres, fun l ↦ ?_⟩
  have hp (j : Fin m) : ((E j.succ).comap (alongBoundary i J).2.boundaryι).IsEffectiveCartier := by
    rw [hres]
    exact (J _).property
  rw [comap_residualFactors hm (fun j ↦ (hE j.succ).locallyPrincipal) _ hp,
    residualFactors_castSucc, hres, hres, colon_self]

end TauCeti.AlgebraicGeometry.BlowupTower
