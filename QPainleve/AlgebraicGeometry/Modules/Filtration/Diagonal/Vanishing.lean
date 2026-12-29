/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.RankBound

/-! # Universal vanishing of intersections at nonpositive index

Vanishing of the recomputed intersections at geometric points forces
the image comparison there. Flatness of the obstruction then prevents
nilpotents from introducing sections on arbitrary test schemes.
-/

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

variable {k : ℕ} (hk : e - ∑ i, c i * (d i : ℤ) = -(k : ℤ))

include h ha hg hk in
/-- Minimal obstruction rank implies vanishing after every base change.
No flatness of the individual principal parts is needed in this direction. -/
theorem iInf_pulled_eq_bot_of_rank
    (hr : isVectorBundleOfRank Y k (cokernel (Δ)))
    {T : Scheme.{u}} (g : T ⟶ Y) : (⨅ i, pulled g (P i (c i))) = ⊥ := by
  have hf := isFlatOver_of_isFiniteLocallyFree (𝟙 Y) (isVectorBundleOfRank_iff.mp hr).choose
  have hz := h.rank_of_cokernel ha hg c hr
  rw [hk, neg_add_cancel, Int.toNat_zero] at hz
  rw [← pulled_iInf_of_flat_cokernel_quotientDiagonal U g
    (fun _ ↦ isFlatOver_id_iff.mp hf _), (eq_bot_iff_isVectorBundleOfRank_zero _).mpr hz,
    pulled_bot]

include h ha hg he hk

/-- At nonpositive index geometric vanishing forces the obstruction itself
to be a vector bundle of the opposite rank. -/
theorem isVectorBundleOfRank_cokernel_iff_geometric_iInf_eq_bot :
    isVectorBundleOfRank Y k (cokernel (Δ)) ↔
      ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
        (⨅ i, pulled x (P i (c i))) = ⊥ := by
  refine ⟨fun hr _ _ _ x ↦ h.iInf_pulled_eq_bot_of_rank ha hg c hk hr x, fun hz ↦ ?_⟩
  have := h.isFinitePresentation_cokernel ha hg c
  obtain ⟨hf, -⟩ := h.universal_iInf_of_geometric ha hg he c fun K _ _ x ↦
    le_antisymm (le_iInf fun i ↦ pulled_mono x (iInf_le _ i)) (by rw [hz x]; exact bot_le)
  apply isVectorBundleOfRank_of_flat_of_geometric hf
  intro K _ _ x
  obtain ⟨n, r, hn, hr, heq⟩ := h.exists_ranks_at_field ha hg he c x
  have := eq_of_isVectorBundleOfRank hn ((eq_bot_iff_isVectorBundleOfRank_zero _).mp (hz x))
  rwa [show r = k by omega] at hr

omit hk in
/-- Vanishing on all geometric fibres detects
vanishing on every test scheme, with intersections recomputed throughout. -/
theorem forall_iInf_pulled_eq_bot_iff_geometric :
    (∀ {T : Scheme.{u}} (g : T ⟶ Y), (⨅ i, pulled g (P i (c i))) = ⊥) ↔
      ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
        (⨅ i, pulled x (P i (c i))) = ⊥ := by
  refine ⟨fun hall _ _ _ x ↦ hall x, fun hz T g ↦ ?_⟩
  by_cases hn : χ ≤ 0
  · obtain ⟨k, hk'⟩ : ∃ k : ℕ, χ = -(k : ℤ) := ⟨(-χ).toNat, by omega⟩
    exact h.iInf_pulled_eq_bot_of_rank ha hg c hk'
      ((h.isVectorBundleOfRank_cokernel_iff_geometric_iInf_eq_bot ha hg he c hk').mpr hz) g
  cases isEmpty_or_nonempty T with
  | inl ht => exact (Subobject.subsingleton_of_isZero (isZero_of_isEmpty _)).elim _ _
  | inr ht =>
    obtain ⟨t⟩ := ht
    let x := Y.fromSpecAlgebraicClosure (g t)
    obtain ⟨n, r, hr, -, heq⟩ := h.exists_ranks_at_field ha hg he c x
    have := eq_of_isVectorBundleOfRank hr ((eq_bot_iff_isVectorBundleOfRank_zero _).mp (hz x))
    omega

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
