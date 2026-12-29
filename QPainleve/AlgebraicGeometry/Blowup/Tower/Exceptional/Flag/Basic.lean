/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Picard
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Colon
public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidualFactors

/-! # Nested representatives of total exceptional classes -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n m : ℕ} (T : BlowupTower X n Y)
    (σ : Fin (m + 1) ↪o Fin n) (E : Fin (m + 1) → Y.IdealSheafData)

/-- Nested effective representatives of the total exceptional classes at
selected stages of a blowup tower. -/
structure IsExceptionalFlag : Prop where
  /-- All the total representatives are Cartier. -/
  cartier : ∀ l, (E l).IsEffectiveCartier
  /-- Their ideals increase with the stage. -/
  mono : Monotone E
  /-- Each representative has the prescribed total class. -/
  class_eq : ∀ l, (mk (cartier l).toInvertibleSheaf)⁻¹ = T.exceptionalClass (σ l)

namespace IsExceptionalFlag

variable {T σ E} (h : T.IsExceptionalFlag σ E)

/-- Each nonfinal factor represents the difference of the two consecutive
selected total exceptional classes. -/
theorem class_residual_castSucc (l : Fin m) :
    (LineBundleClass.mk
      (isEffectiveCartier_residualFactors h.cartier h.mono l.castSucc).toInvertibleSheaf)⁻¹ =
      T.exceptionalClass (σ l.castSucc) / T.exceptionalClass (σ l.succ) := by
  rw [mk_toInvertibleSheaf_congr _ ((h.cartier _).colon (h.cartier _).locallyPrincipal
    (h.mono l.castSucc_lt_succ.le)) (residualFactors_castSucc E l),
    mk_toInvertibleSheaf_colon (h.cartier _) (h.cartier _) (h.mono l.castSucc_lt_succ.le),
    ← h.class_eq, ← h.class_eq, mul_inv, div_eq_mul_inv]

/-- The last factor still represents the last selected total class. -/
theorem class_residual_last :
    (LineBundleClass.mk
      (isEffectiveCartier_residualFactors h.cartier h.mono (Fin.last m)).toInvertibleSheaf)⁻¹ =
      T.exceptionalClass (σ (Fin.last m)) := by
  rw [mk_toInvertibleSheaf_congr _ (h.cartier _) (residualFactors_last E)]
  exact h.class_eq _

end IsExceptionalFlag

end TauCeti.AlgebraicGeometry.BlowupTower
