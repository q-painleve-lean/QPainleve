/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Universal.Vanishing
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Window.Basic

/-! # Bundle ranks for windows of either sign -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]
    {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (h : HasLocalDiagonalIndex P d e) (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))
    (he : ∀ i, ⨆ n, P i n = ⊤) (c : I → ℤ)

local notation "χ" => e - ∑ i, c i * (d i : ℤ)
local notation "U" => fun i ↦ P i (c i)
local notation "Δ" => quotientDiagonal U

include h ha hg he

/-- At nonzero index, the whole window condition is equivalent to the
obstruction being a vector bundle of minimal rank. -/
theorem window_iff_isVectorBundleOfRank_cokernel (hc : χ ≠ 0) :
    Window χ U ↔ isVectorBundleOfRank Y (-χ).toNat (cokernel (Δ)) := by
  rcases hc.lt_or_gt with hn | hp
  · have hk : χ = -(((-χ).toNat : ℕ) : ℤ) := by omega
    rw [h.isVectorBundleOfRank_cokernel_iff_geometric_iInf_eq_bot ha hg he c hk,
      ← h.forall_iInf_pulled_eq_bot_iff_geometric ha hg he c]
    exact ⟨fun hw _ g ↦ hw.vanish hn g,
      fun hz ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ _ g ↦ hz g⟩⟩
  · rw [h.window_iff_epi ha hg he c hp, Int.toNat_eq_zero.mpr (neg_nonpos.mpr hp.le),
      isVectorBundleOfRank_zero, Preadditive.epi_iff_isZero_cokernel]

/-- At nonzero index it suffices to check only the dimensions of the
recomputed intersections at geometric points. -/
theorem window_iff_forall_geometric_rank (hc : χ ≠ 0) :
    Window χ U ↔
      ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
        isVectorBundleOfRank (Spec (.of K)) (χ).toNat
          (⨅ i, pulled x (P i (c i)) : Subobject _) := by
  rcases hc.lt_or_gt with hn | hp
  · rw [h.window_iff_isVectorBundleOfRank_cokernel ha hg he c hc,
      h.isVectorBundleOfRank_cokernel_iff_geometric_iInf_eq_bot ha hg he c
        (show χ = -(((-χ).toNat : ℕ) : ℤ) by omega), Int.toNat_eq_zero.mpr hn.le]
    simp only [eq_bot_iff_isVectorBundleOfRank_zero]
  · rw [h.window_iff_epi ha hg he c hp,
      h.epi_iff_forall_geometric_rank ha hg he c (Int.toNat_of_nonneg hp.le)]

/-- On every test scheme a nonzero-index window has both predicted ranks,
including the rank zero term. -/
theorem ranks_pulled_of_window (hc : χ ≠ 0) (hw : Window χ U)
    {T : Scheme.{u}} (g : T ⟶ Y) :
    isVectorBundleOfRank T (χ).toNat (⨅ i, pulled g (P i (c i)) : Subobject _) ∧
      isVectorBundleOfRank T (-χ).toNat
        (cokernel (quotientDiagonal (fun i ↦ pulled g (P i (c i))))) := by
  obtain ⟨ha', hg', -⟩ := pulled_filtration_of_grade_rank ha hg he g
  have hk := (isVectorBundleOfRank _ _).prop_of_iso (pulledDiagonalCokernelIso U g)
    (isVectorBundleOfRank_pullback g
      ((h.window_iff_isVectorBundleOfRank_cokernel ha hg he c hc).mp hw))
  exact ⟨((h.baseChange g).universal_iInf_rank_of_cokernel ha' hg' c
    (n := (χ).toNat) (by omega) hk).2, hk⟩

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
