/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.Algebra.BigOperators.Fin
import TauCeti.Order.Fin.Induction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction

/-! # Successive differences of nested effective Cartier divisors

For increasing ideals the residual factors are the successive differences
of the associated divisors, followed by the last divisor. This description
retains the scheme structure of the original divisors.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} {m : ℕ} (E : Fin (m + 1) → X.IdealSheafData)

/-- The residual factors of a nested family of Cartier ideals, including
the last ideal as the final factor. -/
noncomputable def residualFactors : Fin (m + 1) → X.IdealSheafData :=
  Fin.snoc (fun j : Fin m ↦ (E j.castSucc).colon (E j.succ)) (E (Fin.last m))

@[simp] theorem residualFactors_castSucc (j : Fin m) :
    residualFactors E j.castSucc = (E j.castSucc).colon (E j.succ) :=
  Fin.snoc_castSucc ..

@[simp] theorem residualFactors_last :
    residualFactors E (Fin.last m) = E (Fin.last m) :=
  Fin.snoc_last ..

/-- Each residual divisor is a closed subscheme of the corresponding total divisor. -/
theorem le_residualFactors (l : Fin (m + 1)) : E l ≤ residualFactors E l := by
  induction l using Fin.lastCases with
  | last => rw [residualFactors_last]
  | cast j => rw [residualFactors_castSucc]; exact le_colon _ _

variable {E} (hc : ∀ i, (E i).IsEffectiveCartier) (hm : Monotone E)

include hc hm in
/-- Each residual ideal is again Cartier. -/
theorem isEffectiveCartier_residualFactors (i : Fin (m + 1)) :
    (residualFactors E i).IsEffectiveCartier := by
  induction i using Fin.lastCases with
  | last => rw [residualFactors_last]; exact hc _
  | cast j =>
    rw [residualFactors_castSucc]
    exact (hc _).colon (hc _).locallyPrincipal (hm j.castSucc_lt_succ.le)

variable (hp : ∀ j : Fin m, ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
  ∃ a : Γ(X, U), (E j.succ).ideal U = Ideal.span {a})

include hm hp in
/-- Every divisor is the scheme-theoretic sum of the remaining factors. -/
theorem prod_Ici_residualFactors (i : Fin (m + 1)) :
    ∏ j ∈ Finset.Ici i, residualFactors E j = E i := by
  induction i using Fin.reverseInduction with
  | last => rw [← Fin.top_eq_last, Finset.Ici_top, Finset.prod_singleton, Fin.top_eq_last,
      residualFactors_last]
  | cast j ih =>
    rw [Fin.prod_Ici_castSucc, ih, residualFactors_castSucc]
    exact ((E _).eq_colon_mul _ (hp j) (hm j.castSucc_lt_succ.le)).symm

include hm hp in
/-- Taking residual factors commutes with any pullback retaining
Cartier denominators. -/
theorem comap_residualFactors (f : Y ⟶ X)
    (hf : ∀ j : Fin m, ((E j.succ).comap f).IsEffectiveCartier) (i : Fin (m + 1)) :
    (residualFactors E i).comap f = residualFactors (fun j ↦ (E j).comap f) i := by
  induction i using Fin.lastCases with
  | last => simp only [residualFactors_last]
  | cast j =>
    rw [residualFactors_castSucc, residualFactors_castSucc]
    exact comap_colon _ _ (hp j) (hm j.castSucc_lt_succ.le) f (hf j)

include hm in
/-- The suffix products determine the factors uniquely, even among
arbitrary ideal sheaves. -/
theorem eq_residualFactors_iff (hs : ∀ j : Fin m, (E j.succ).IsEffectiveCartier)
    {D : Fin (m + 1) → X.IdealSheafData} :
    D = residualFactors E ↔ ∀ i, ∏ j ∈ Finset.Ici i, D j = E i := by
  refine ⟨fun h ↦ h.symm ▸
    prod_Ici_residualFactors hm (fun j ↦ (hs j).locallyPrincipal), fun hd ↦ ?_⟩
  funext i
  induction i using Fin.lastCases with
  | last =>
    simpa only [← Fin.top_eq_last, Finset.Ici_top, Finset.prod_singleton, residualFactors_last]
      using (hd (Fin.last m)).trans (residualFactors_last E).symm
  | cast j =>
    have h := hd j.castSucc
    rw [Fin.prod_Ici_castSucc, hd] at h
    rw [residualFactors_castSucc, ← h, (hs j).mul_colon_cancel_right]

variable {i j : Fin (m + 1)} (hij : i ≤ j)
    (hu : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j →
      E l.castSucc = residualFactors E l.castSucc ⊓ E l.succ)

include hu hij in
/-- Gluing on the discarded interval gives the endpoint inclusion. -/
theorem le_of_eq_residualFactors_inf_succ : E i ≤ E j := by
  induction i, j, hij using Fin.le_induction_castSucc with
  | refl => exact le_rfl
  | succ i l hle ih =>
    exact (ih (fun a ha hb ↦ hu a ha (hb.trans l.castSucc_lt_succ))).trans
      ((hu l hle l.castSucc_lt_succ).le.trans inf_le_right)

end AlgebraicGeometry.Scheme.IdealSheafData
