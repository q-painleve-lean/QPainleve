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

/-- Tensoring by an ideal representing a total exceptional divisor subtracts one
from the corresponding Picard coordinate. -/
theorem mk_tensorProduct_total {T : BlowupTower X n Y} {L : InvertibleSheaf Y}
    {a : Additive (LineBundleClass X) × (Fin n → ℤ)}
    (ha : LineBundleClass.mk L = (T.picardHom a).toMul)
    {J : Y.IdealSheafData} (hJ : J.IsEffectiveCartier) {j : Fin n}
    (hj : (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ = T.exceptionalClass j) :
    LineBundleClass.mk (L.tensorProduct hJ.toInvertibleSheaf) =
      (T.picardHom (a - (0, Pi.single j (1 : ℤ)))).toMul := by
  rw [mk_tensorProduct, ha, map_sub, toMul_sub, picardHom_apply_single, toMul_ofMul,
    ← hj, div_inv_eq_mul]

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

local notation "P" => Additive (LineBundleClass X) × (Fin n → ℤ)
local notation "C " l:arg => ((0, Pi.single (σ l) (1 : ℤ)) : P)

variable {L : InvertibleSheaf Y} {a : Additive (LineBundleClass X) × (Fin n → ℤ)}

/-- Subtracting one residual divisor moves a unit to the next coordinate. -/
theorem mk_tensorProduct_residual (ha : LineBundleClass.mk L = (T.picardHom a).toMul)
    (j : Fin m) :
    LineBundleClass.mk (L.tensorProduct
      (isEffectiveCartier_residualFactors h.cartier h.mono j.castSucc).toInvertibleSheaf) =
      (T.picardHom (a - (C j.castSucc - C j.succ))).toMul := by
  rw [mk_tensorProduct, ha, map_sub, map_sub T.picardHom, toMul_sub, toMul_sub,
    picardHom_apply_single, picardHom_apply_single, toMul_ofMul, toMul_ofMul,
    ← h.class_residual_castSucc, div_inv_eq_mul]

end IsExceptionalFlag

end TauCeti.AlgebraicGeometry.BlowupTower
