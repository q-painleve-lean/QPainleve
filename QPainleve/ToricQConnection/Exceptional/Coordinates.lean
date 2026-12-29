/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Exceptional.Sign

/-! # Marked edge contributions in the Picard group of a blowup tower -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.BlowupTower

namespace QPainleve.ToricQConnection

universe u

variable {K ι : Type*} [Ring K] [Fintype ι] {n : ι → ℕ}
    {V : ∀ r, Fin (n r + 1) → Type*}
    [∀ r j, AddCommGroup (V r j)] [∀ r j, Module K (V r j)]
    (edge : ∀ r (j : Fin (n r)), V r j.succ →ₗ[K] V r j.castSucc)
    {X Y : Scheme.{u}} {m : ℕ} (T : BlowupTower X m Y)
    (σ : (Σ r, Fin (n r)) ≃ Fin m)

/-- If every blowup is marked, the sum of the forward indices gives
the exceptional coordinates, in the order of the tower. -/
theorem markedExceptionalContribution_eq_picardHom
    (v : Fin m → ℤ) (hv : ∀ r j, v (σ ⟨r, j⟩) = (edge r j).index) :
    markedExceptionalContribution (V := V) edge T σ = T.picardHom (0, v) := by
  apply Additive.toMul.injective
  rw [markedExceptionalContribution_eq_sum, picardHom_apply_toMul, ← σ.prod_comp,
    Fintype.prod_sigma]
  simp [hv]

end QPainleve.ToricQConnection
