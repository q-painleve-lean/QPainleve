/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Intersection
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Line

/-! # The expected geometric rank detects a universal intersection -/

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

include h ha hg he

/-- At nonnegative index, surjectivity can be tested using only the dimensions
of the intersections recomputed at geometric points. This includes index zero. -/
theorem epi_iff_forall_geometric_rank {r : ℕ} (hr : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) :
    Epi (quotientDiagonal (fun i ↦ P i (c i))) ↔
      ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
        isVectorBundleOfRank (Spec (.of K)) r (⨅ i, pulled x (P i (c i)) : Subobject _) := by
  rw [h.epi_iff_forall_geometric ha hg c]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  refine (hasLocalDiagonalIndex_iff.mp h x).epi_iff_rank
    (fun i ↦ (pulled_mono x).comp_antitone (ha i)) c ?_ hr
  intro i n _
  exact grade_rank_pulled_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i) x n
    (fun j _ ↦ hg i j)

/-- At positive index the universal window condition is equivalent to
surjectivity. At zero the window condition alone imposes no restriction. -/
theorem window_iff_epi (hc : 0 < e - ∑ i, c i * (d i : ℤ)) :
    Window (e - ∑ i, c i * (d i : ℤ)) (fun i ↦ P i (c i)) ↔
      Epi (quotientDiagonal (fun i ↦ P i (c i))) := by
  refine ⟨fun hw ↦ ?_, h.window_of_epi ha hg he c⟩
  rw [h.epi_iff_forall_geometric_rank ha hg he c (Int.toNat_of_nonneg hc.le)]
  intro K _ _ x
  exact (hw.baseChange x).fixedRank hc

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
