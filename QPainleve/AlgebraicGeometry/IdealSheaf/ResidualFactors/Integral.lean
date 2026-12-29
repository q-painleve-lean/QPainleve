/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidualFactors
import QPainleve.Order.Fiber.Consecutive
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-! # Integrality of residual factors under passage to a subfamily -/

public section

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {m n : ℕ} {E : Fin (m + 1) → X.IdealSheafData}
    (hc : ∀ i, (E i).IsEffectiveCartier) (hm : Monotone E)
    (hs : StrictMono E)

include hm in
/-- Each nonempty difference makes the family strictly increasing. -/
theorem strictMono_of_nonempty_residualFactors
    (hn : ∀ i : Fin m, Nonempty (residualFactors E i.castSucc).subscheme) :
    StrictMono E := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ lt_of_le_of_ne (hm i.castSucc_le_succ) ?_
  intro he
  have H := (residualFactors E i.castSucc).nonempty_subscheme_iff_ne_top.mp (hn i)
  exact H (by rw [residualFactors_castSucc, he, colon_self])

/-- If the successor ideal lies between the endpoints and agrees with the last
ideal only at the last index, an integral residual at `i` stays
integral after moving the other endpoint to `j` exactly for consecutive indices. -/
theorem isIntegral_colon_iff_of_residualFactors {i j : Fin (m + 1)}
    (hij : i < j) (hI : (E i).IsEffectiveCartier)
    (hJ : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ a : Γ(X, U), (E j).ideal U = Ideal.span {a})
    (hS : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), (E ⟨i.val + 1, by omega⟩).ideal U = Ideal.span {a})
    (hiS : E i ≤ E ⟨i.val + 1, by omega⟩)
    (hSj : E ⟨i.val + 1, by omega⟩ ≤ E j)
    (he : E ⟨i.val + 1, by omega⟩ = E j → (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = j)
    (hi : IsIntegral (residualFactors E i).subscheme) :
    IsIntegral ((E i).colon (E j)).subscheme ↔ i.val + 1 = j.val := by
  induction i using Fin.lastCases with
  | last => exact (hij.not_ge (Fin.le_last _)).elim
  | cast a =>
    rw [residualFactors_castSucc] at hi
    have H : E a.succ = E j ↔ a.succ = j := ⟨he, congrArg E⟩
    rw [hI.isIntegral_colon_iff_eq (J := E a.succ) hS hJ hiS hSj,
      H, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]

include hc hs in
/-- A subfamily still has integral residual factors exactly when its
indices form a full suffix. Only the starting factors of the selected
intervals and the final factor need to be integral. -/
theorem isIntegral_residualFactors_comp_iff (σ : Fin (n + 1) ↪o Fin (m + 1))
    (hi : ∀ j : Fin n, IsIntegral (residualFactors E (σ j.castSucc)).subscheme)
    [IsIntegral (E (Fin.last m)).subscheme] :
    (∀ i, IsIntegral (residualFactors (E ∘ σ) i).subscheme) ↔
      Set.range σ = Set.Ici (σ 0) := by
  rw [σ.range_eq_Ici_iff]
  have hstep (j : Fin n) :
      IsIntegral (residualFactors (E ∘ σ) j.castSucc).subscheme ↔
        (σ j.castSucc).val + 1 = (σ j.succ).val := by
    rw [residualFactors_castSucc]
    have hlt := σ.strictMono j.castSucc_lt_succ
    exact isIntegral_colon_iff_of_residualFactors hlt (hc _)
      (hc _).locallyPrincipal (hc _).locallyPrincipal
      (hs.monotone (Nat.le_succ _)) (hs.monotone (Nat.succ_le_of_lt hlt))
      (fun h ↦ hs.injective h) (hi j)
  have hl : IsIntegral (residualFactors (E ∘ σ) (Fin.last n)).subscheme ↔
      σ (Fin.last n) = Fin.last m := by
    rw [residualFactors_last, Function.comp_apply]
    refine ⟨fun h ↦ hs.injective ((hc _).eq_of_le_of_isIntegral (hc _).locallyPrincipal
      (hs.monotone (Fin.le_last _))), fun h ↦ ?_⟩
    rw [h]
    infer_instance
  exact ⟨fun h ↦ ⟨fun j ↦ (hstep j).mp (h _), hl.mp (h _)⟩,
    fun h ↦ Fin.lastCases (hl.mpr h.2) (fun j ↦ (hstep j).mpr (h.1 j))⟩

end AlgebraicGeometry.Scheme.IdealSheafData
