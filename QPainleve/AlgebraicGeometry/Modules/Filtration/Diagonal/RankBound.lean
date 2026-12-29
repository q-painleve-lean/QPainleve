/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Obstruction
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Presentation
import QPainleve.AlgebraicGeometry.VectorBundle.Field
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.FiniteFlat

/-! # The two ranks of the diagonal at a field point -/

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

/-- On a field fibre both defects have finite rank, and the difference is
the signed index. Here the intersection is recomputed, whereas the obstruction
can be pulled back directly. -/
theorem exists_ranks_at_field {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y) :
    ∃ n k : ℕ,
      isVectorBundleOfRank (Spec (.of K)) n (⨅ i, pulled x (P i (c i)) : Subobject _) ∧
      isVectorBundleOfRank (Spec (.of K)) k ((pullback x).obj (cokernel (Δ))) ∧
      (n : ℤ) - k = χ := by
  have := h.isFinitePresentation_cokernel ha hg c
  obtain ⟨k, hk⟩ := exists_isVectorBundleOfRank_of_field ((pullback x).obj (cokernel (Δ)))
  obtain ⟨n, hn, heq⟩ := (hasLocalDiagonalIndex_iff.mp h x).exists_rank_of_cokernel
    (fun i ↦ (pulled_mono x).comp_antitone (ha i))
    (fun i n ↦ grade_rank_pulled_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i) x n
      (fun j _ ↦ hg i j)) c
    ((isVectorBundleOfRank _ k).prop_of_iso (pulledDiagonalCokernelIso U x) hk)
  exact ⟨n, k, hn, hk, heq⟩

/-- For a flat obstruction, a constant geometric intersection rank determines
the obstruction rank by the signed index. -/
theorem isVectorBundleOfRank_cokernel_of_geometric_rank {n k : ℕ}
    (hnk : (n : ℤ) - k = χ) (hf : (cokernel (Δ)).IsFlatOver (𝟙 Y))
    (hn : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      isVectorBundleOfRank (Spec (.of K)) n (⨅ i, pulled x (P i (c i)) : Subobject _)) :
    isVectorBundleOfRank Y k (cokernel (Δ)) := by
  have := h.isFinitePresentation_cokernel ha hg c
  apply isVectorBundleOfRank_of_flat_of_geometric hf
  intro K _ _ x
  obtain ⟨r, s, hr, hs, hrs⟩ := h.exists_ranks_at_field ha hg he c x
  have := eq_of_isVectorBundleOfRank hr (hn K x)
  rwa [show s = k by omega] at hs

/-- For nonpositive index the fibre intersection vanishes exactly at the
minimal possible obstruction rank. This includes the balanced cut. -/
theorem iInf_pulled_eq_bot_iff_rank_le {k : ℕ} (hk : χ = -(k : ℤ))
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y) :
    (⨅ i, pulled x (P i (c i))) = ⊥ ↔
      ∃ r : ℕ, isVectorBundleOfRank (Spec (.of K)) r ((pullback x).obj (cokernel (Δ))) ∧
        r ≤ k := by
  obtain ⟨n, r, hn, hr, heq⟩ := h.exists_ranks_at_field ha hg he c x
  rw [eq_bot_iff_isVectorBundleOfRank_zero]
  constructor
  · intro hz
    have := eq_of_isVectorBundleOfRank hn hz
    exact ⟨r, hr, by omega⟩
  · rintro ⟨s, hs, hle⟩
    have := eq_of_isVectorBundleOfRank hr hs
    rwa [show n = 0 by omega] at hn

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
