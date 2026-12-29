/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import QPainleve.Algebra.BigOperators.Fin

/-! # Reconstructing an exceptional flag from its residual factors -/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n m : ℕ} (T : BlowupTower X n Y)
    (σ : Fin (m + 1) ↪o Fin n) {C : Fin (m + 1) → Y.IdealSheafData}

/-- Cartier representatives of the consecutive differences and the final total class
are the residual factors of an exceptional flag, obtained by taking suffix products. -/
theorem exists_isExceptionalFlag_of_residual_classes (hC : ∀ i, (C i).IsEffectiveCartier)
    (hstep : ∀ j : Fin m, (mk (hC j.castSucc).toInvertibleSheaf)⁻¹ =
      T.exceptionalClass (σ j.castSucc) / T.exceptionalClass (σ j.succ))
    (hlast : (mk (hC (Fin.last m)).toInvertibleSheaf)⁻¹ = T.exceptionalClass (σ (Fin.last m))) :
    ∃ E, T.IsExceptionalFlag σ E ∧ residualFactors E = C := by
  let E := fun i ↦ ∏ k ∈ Finset.Ici i, C k
  have hc : ∀ i, (E i).IsEffectiveCartier := fun _ ↦
    TauCeti.isEffectiveCartier_prod fun k _ ↦ hC k
  have hm : Monotone E := by
    refine Fin.monotone_iff_le_succ.mpr fun j ↦ ?_
    dsimp only [E]
    rw [Fin.prod_Ici_castSucc]
    exact fun _ ↦ Ideal.mul_le_right
  refine ⟨E, ⟨hc, hm, fun i ↦ ?_⟩,
    ((eq_residualFactors_iff hm (fun j ↦ hc j.succ)).mpr fun _ ↦ rfl).symm⟩
  rw [mk_toInvertibleSheaf_prod _ (fun k _ ↦ hC k),
    Finset.prod_attach _ (fun k ↦ mk (hC k).toInvertibleSheaf), ← Finset.prod_inv_distrib]
  refine Fin.prod_Ici_eq_of_mul_eq (g := fun j ↦ T.exceptionalClass (σ j)) ?_ hlast i
  intro j
  rw [hstep, div_mul_cancel]

end TauCeti.AlgebraicGeometry.BlowupTower
