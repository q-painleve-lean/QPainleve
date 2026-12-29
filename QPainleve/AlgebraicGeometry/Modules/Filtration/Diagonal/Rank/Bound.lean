/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Obstruction
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Presentation
import QPainleve.AlgebraicGeometry.Modules.Subobject.Sup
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

omit [Fintype I] in
include ha hg he in
/-- Pullback by images preserves antitonicity, the grade ranks and exhaustiveness. -/
theorem pulled_filtration_of_grade_rank {T : Scheme.{u}} (g : T ⟶ Y) :
    (∀ i, Antitone (fun n ↦ pulled g (P i n))) ∧
    (∀ i n, isVectorBundleOfRank T (d i)
      (cokernel (ofLE _ _ (pulled_mono g (ha i (Int.le_add_one (le_refl n))))))) ∧
    ∀ i, ⨆ n, pulled g (P i n) = ⊤ :=
  ⟨fun i ↦ (pulled_mono g).comp_antitone (ha i),
    fun i n ↦ grade_rank_pulled_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i) g n
      (fun j _ ↦ hg i j),
    fun i ↦ by rw [← pulled_iSup, he, pulled_top]⟩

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
  obtain ⟨ha', hg', -⟩ := pulled_filtration_of_grade_rank ha hg he x
  obtain ⟨n, hn, heq⟩ := (hasLocalDiagonalIndex_iff.mp h x).exists_rank_of_cokernel ha' hg' c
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

/-- Bounds on the two ranks are equivalent when their difference is the index. -/
theorem iInf_rank_le_iff_cokernel_rank_le {n k : ℕ} (hnk : (n : ℤ) - k = χ)
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y) :
    (∃ r : ℕ, isVectorBundleOfRank (Spec (.of K)) r
      (⨅ i, pulled x (P i (c i)) : Subobject _) ∧ r ≤ n) ↔
      ∃ s : ℕ, isVectorBundleOfRank (Spec (.of K)) s ((pullback x).obj (cokernel (Δ))) ∧
        s ≤ k := by
  obtain ⟨p, q, hp, hq, heq⟩ := h.exists_ranks_at_field ha hg he c x
  constructor
  · rintro ⟨r, hr, hle⟩
    have := eq_of_isVectorBundleOfRank hp hr
    exact ⟨q, hq, by omega⟩
  · rintro ⟨s, hs, hle⟩
    have := eq_of_isVectorBundleOfRank hq hs
    exact ⟨p, hp, by omega⟩

/-- At the minimal pair the intersection bound forces equality. -/
theorem minimal_iInf_rank_iff_cokernel_rank_le {K : Type u} [Field K]
    (x : Spec (.of K) ⟶ Y) :
    isVectorBundleOfRank (Spec (.of K)) (χ).toNat
      (⨅ i, pulled x (P i (c i)) : Subobject _) ↔
      ∃ s : ℕ, isVectorBundleOfRank (Spec (.of K)) s ((pullback x).obj (cokernel (Δ))) ∧
        s ≤ (-χ).toNat := by
  rw [← h.iInf_rank_le_iff_cokernel_rank_le ha hg he c (n := (χ).toNat)
    (k := (-χ).toNat) (by omega) x]
  refine ⟨fun hr ↦ ⟨_, hr, le_rfl⟩, ?_⟩
  rintro ⟨r, hr, hle⟩
  obtain ⟨p, q, hp, -, heq⟩ := h.exists_ranks_at_field ha hg he c x
  have := eq_of_isVectorBundleOfRank hp hr
  rwa [show r = (χ).toNat by omega] at hr

/-- For nonpositive index the fibre intersection vanishes exactly at the
minimal possible obstruction rank. This includes the balanced cut. -/
theorem iInf_pulled_eq_bot_iff_rank_le {k : ℕ} (hk : χ = -(k : ℤ))
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ Y) :
    (⨅ i, pulled x (P i (c i))) = ⊥ ↔
      ∃ r : ℕ, isVectorBundleOfRank (Spec (.of K)) r ((pullback x).obj (cokernel (Δ))) ∧
        r ≤ k := by
  rw [← h.iInf_rank_le_iff_cokernel_rank_le ha hg he c (n := 0) (k := k) (by omega) x,
    eq_bot_iff_isVectorBundleOfRank_zero]
  simp

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
