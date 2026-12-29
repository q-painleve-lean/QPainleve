/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Components
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Reconstruction
import QPainleve.Order.Fiber.Consecutive

/-! # An exceptional flag with regular integral residual curves -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {D X Y : Scheme.{u}} {i : D ⟶ X} {n : ℕ}

variable {m : ℕ}

/-- Selecting every occurrence of a centre from a given stage onwards
gives a flag with regular integral residual curves. The total transforms
all cut out the original centre on the boundary. -/
theorem WithBoundary.HasExceptionalComponents.exists_isExceptionalFlag
    {T : WithBoundary i n Y} {J : Fin n → D.IdealSheafData}
    (h : T.HasExceptionalComponents J) (σ : Fin (m + 1) ↪o Fin n)
    (hr : ∀ b, b ∈ Set.range σ ↔ σ 0 ≤ b ∧ J b = J (σ 0)) :
    ∃ E, T.toTower.IsExceptionalFlag σ E ∧
      (∀ j, (E j).comap T.boundaryι = J (σ 0)) ∧
      ∀ j, IsRegular (residualFactors E j).subscheme ∧
        IsIntegral (residualFactors E j).subscheme ∧
        topologicalKrullDim (residualFactors E j).subscheme = 1 := by
  obtain ⟨_, he, hn, hl⟩ := (σ.fiber_Ici_iff_mem_range J (σ 0)).mpr ⟨rfl, hr⟩
  let L (j) := T.toTower.exceptionalClass (σ j)
  let A : Fin (m + 1) → LineBundleClass Y :=
    Fin.lastCases (L (Fin.last m)) (fun j ↦ L j.castSucc / L j.succ)
  let K (j : Fin (m + 1)) := if j = Fin.last m then J (σ 0) else ⊤
  have H (j) : HasBoundaryCurve T.boundaryι (K j) (A j) := by
    induction j using Fin.lastCases with
    | last =>
      simpa only [A, K, L, Fin.lastCases_last, ite_true, he] using
        h.terminal (σ (Fin.last m)) (by rw [he]; exact hl)
    | cast j =>
      simpa only [A, K, L, Fin.lastCases_castSucc, ite_eq_right j.castSucc_ne_last] using
        h.consecutive _ _ (σ.strictMono j.castSucc_lt_succ)
          ((he j.succ).trans (he j.castSucc).symm) (by rw [he]; exact hn j)
  choose C hC hreg hint hd hcut hc using H
  obtain ⟨E, hE, hres⟩ := T.toTower.exists_isExceptionalFlag_of_residual_classes σ hC
    (fun j ↦ by rw [hc]; simp only [A, L, Fin.lastCases_castSucc])
    (by rw [hc]; simp only [A, L, Fin.lastCases_last])
  refine ⟨E, hE, fun j ↦ ?_, ?_⟩
  · rw [← prod_Ici_residualFactors hE.mono (fun l ↦ (hE.cartier l.succ).locallyPrincipal),
      hres, comap_prod]
    rw [Finset.prod_eq_single_of_mem (Fin.last m) (Finset.mem_Ici.mpr (Fin.le_last j))]
    · simp [hcut, K]
    · intro l _ hl
      simp [hcut, K, hl]
  · rw [hres]
    exact fun j ↦ ⟨hreg j, hint j, hd j⟩

/-- From any chosen blowup onwards, take exactly the occurrences of its
centre. Their exceptional classes have simultaneous representatives whose
residual factors are regular integral curves, including the one-term case. -/
theorem exists_isExceptionalFlag_integral_alongBoundary [IsClosedImmersion i]
    [IsNoetherian X] [IsIntegral X]
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier})
    (hJ : ∀ j, ∃ p : D, IsClosed ({p} : Set D) ∧ (J j).val = (D.fromSpecResidueField p).ker)
    (ht : IsRegularPointTower X (alongBoundary i J).2.toTower) (a : Fin n) :
    let M := alongBoundary i J
    ∃ (m : ℕ) (σ : Fin (m + 1) ↪o Fin n) (E : Fin (m + 1) → M.1.IdealSheafData),
      σ 0 = a ∧ (∀ b, b ∈ Set.range σ ↔ a ≤ b ∧ (J b).val = (J a).val) ∧
      M.2.toTower.IsExceptionalFlag σ E ∧
      (∀ j, (E j).comap M.2.boundaryι = (J a).val) ∧
      ∀ j, IsRegular (residualFactors E j).subscheme ∧
        IsIntegral (residualFactors E j).subscheme ∧
        topologicalKrullDim (residualFactors E j).subscheme = 1 := by
  let K (j) := (J j).val
  obtain ⟨m, σ, hs⟩ := OrderEmbedding.exists_fiber_Ici K a
  obtain ⟨ha, hr⟩ := (σ.fiber_Ici_iff_mem_range K a).mp hs
  obtain ⟨E, hE, hcut, hreg⟩ :=
    (hasExceptionalComponents_alongBoundary J hJ ht).exists_isExceptionalFlag σ (ha.symm ▸ hr)
  exact ⟨m, σ, E, ha, hr, hE, ha ▸ hcut, hreg⟩

end TauCeti.AlgebraicGeometry.BlowupTower
