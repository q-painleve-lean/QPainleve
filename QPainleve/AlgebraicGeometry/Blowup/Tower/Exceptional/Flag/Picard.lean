/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Basic
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-! # Picard coordinates and degrees on residual exceptional divisors -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules CategoryTheory.MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag

variable {X Y : Scheme.{u}} {n m : ℕ} {T : BlowupTower X n Y}
    {σ : Fin (m + 1) ↪o Fin n} {E : Fin (m + 1) → Y.IdealSheafData}
    (h : T.IsExceptionalFlag σ E)

local notation "P" => Additive (LineBundleClass X) × (Fin n → ℤ)
local notation "C " l:arg => ((0, Pi.single (σ l) (1 : ℤ)) : P)

variable {L : InvertibleSheaf Y} {a : Additive (LineBundleClass X) × (Fin n → ℤ)}

include h

/-- Subtracting the total transform decreases one exceptional coordinate. -/
theorem mk_tensorProduct_total (ha : LineBundleClass.mk L = (T.picardHom a).toMul)
    (j : Fin (m + 1)) :
    LineBundleClass.mk (L.tensorProduct (h.cartier j).toInvertibleSheaf) =
      (T.picardHom (a - C j)).toMul := by
  rw [mk_tensorProduct, ha, map_sub, toMul_sub, picardHom_apply_single, toMul_ofMul,
    ← h.class_eq, div_inv_eq_mul]

/-- Subtracting one residual divisor moves a unit to the next coordinate. -/
theorem mk_tensorProduct_residual (ha : LineBundleClass.mk L = (T.picardHom a).toMul)
    (j : Fin m) :
    LineBundleClass.mk (L.tensorProduct
      (isEffectiveCartier_residualFactors h.cartier h.mono j.castSucc).toInvertibleSheaf) =
      (T.picardHom (a - (C j.castSucc - C j.succ))).toMul := by
  rw [mk_tensorProduct, ha, map_sub, map_sub T.picardHom, toMul_sub, toMul_sub,
    picardHom_apply_single, picardHom_apply_single, toMul_ofMul, toMul_ofMul,
    ← h.class_residual_castSucc, div_inv_eq_mul]

variable (k : Type u) [Field k]
    [Y.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [T.toBase.IsOver (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (ht : IsRegularPointTower X T)

local notation "D " l:arg => residualFactors E l
local notation "δ " l:arg => (IsRegularPointTower.centreResidueDegree k ht (σ l) : ℤ)

include ht

/-- The degree on a residual divisor is the forward difference of the exceptional
coefficients weighted by residue degrees, with zero beyond the last stage. -/
theorem intersectionNumber_residual_picardHom (i : Fin (m + 1))
    (hd : topologicalKrullDim (D i).subscheme < 2) (a : P) :
    intersectionNumber k (D i).subschemeι (T.picardHom a).toMul =
      Fin.lastCases (motive := fun _ ↦ ℤ) 0 (fun j ↦ δ j.succ * a.2 (σ j.succ)) i -
        δ i * a.2 (σ i) := by
  have hD := isEffectiveCartier_residualFactors h.cartier h.mono
  induction i using Fin.lastCases with
  | last =>
    rw [ht.intersectionNumber_of_exceptionalClass k (hD _) hd h.class_residual_last,
      Fin.lastCases_last, zero_sub, neg_mul]
  | cast j =>
    rw [ht.intersectionNumber_of_exceptionalClass_div k (hD _) hd
      (σ.strictMono j.castSucc_lt_succ).ne (h.class_residual_castSucc j),
      Fin.lastCases_castSucc]

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
