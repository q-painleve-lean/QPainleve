/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Integral.Basic
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Rigidity

/-! # Integral flags of the actual total transforms along a boundary -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

/-- Rigidity identifies every member of the integral flag at a repeated
centre with the corresponding total transform. This works over a perfect
field when the surface has only constant global functions. -/
theorem exists_isExceptionalFlag_totalExceptional_integral_alongBoundary
    {B X : Scheme.{u}} {i : B ⟶ X} [IsClosedImmersion i] {n : ℕ}
    (J : Fin n → {I : B.IdealSheafData // I.IsEffectiveCartier})
    (k : Type u) [Field k] [PerfectField k] [X.Over (Spec (.of k))]
    [IsIntegral X] [IsNoetherian X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    (ht : IsClosedPointTower X (alongBoundary i J).2.toTower)
    (h₀ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X)) (a : Fin n) :
    let M := alongBoundary i J
    let A := fun j ↦ (M.2.toTower.totalExceptional j).val
    ∃ (m : ℕ) (σ : Fin (m + 1) ↪o Fin n),
      σ 0 = a ∧ (∀ b, b ∈ Set.range σ ↔ a ≤ b ∧ (J b).val = (J a).val) ∧
      M.2.toTower.IsExceptionalFlag σ (A ∘ σ) ∧
      (∀ j, (A (σ j)).comap M.2.boundaryι = (J a).val) ∧
      ∀ j, IsRegular (residualFactors (A ∘ σ) j).subscheme ∧
        IsIntegral (residualFactors (A ∘ σ) j).subscheme ∧
        topologicalKrullDim (residualFactors (A ∘ σ) j).subscheme = 1 := by
  let M := alongBoundary i J
  let T := M.2.toTower
  let f := X ↘ Spec (.of k)
  let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  obtain ⟨m, σ, E, ha, hs, h, hcut, hc⟩ :=
    exists_isExceptionalFlag_integral_alongBoundary (i := i) J (ht.isRegularPointTower f) a
  have hE : E = (fun j ↦ (T.totalExceptional j).val) ∘ σ := funext fun j ↦
    ht.eq_totalExceptional_of_mk_eq k h₀ (σ j) (h.cartier j) (h.class_eq j)
  subst E
  exact ⟨m, σ, ha, hs, h, hcut, hc⟩

end TauCeti.AlgebraicGeometry.BlowupTower
