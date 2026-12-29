/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.RankBound

/-! # Universal intersections with excess dimension -/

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

/-- An obstruction bundle is equivalent to a universal intersection of
the corresponding rank, also when both ranks are positive. The comparison
is required on subobjects and on their inclusions. -/
theorem isVectorBundleOfRank_cokernel_iff_universal_iInf_rank {n k : ℕ}
    (hnk : (n : ℤ) - k = χ) :
    isVectorBundleOfRank Y k (cokernel (Δ)) ↔
      PreservesIntersection U ∧
        (∀ {T : Scheme.{u}} (g : T ⟶ Y),
          Mono ((pullback g).map (⨅ i, P i (c i) : Subobject M).arrow)) ∧
        isVectorBundleOfRank Y n (⨅ i, P i (c i) : Subobject M) := by
  have := h.isFinitePresentation_cokernel ha hg c
  constructor
  · intro hk
    have hf := isFlatOver_of_isFiniteLocallyFree (𝟙 Y) (isVectorBundleOfRank_iff.mp hk).choose
    have hr := h.universal_iInf_rank_of_geometric ha hg he c
      (fun _ _ _ x ↦ pulled_iInf_of_flat_cokernel_quotientDiagonal U x
        (fun _ ↦ isFlatOver_id_iff.mp hf _))
      ((isVectorBundleOfRank_cokernel_quotientDiagonal_iff_geometric U hf k).mp hk)
    rwa [show (χ + (k : ℤ)).toNat = n by omega] at hr
  rintro ⟨hp, hm, hn⟩
  have hcomp {T : Scheme.{u}} (g : T ⟶ Y) :
      pulled g (⨅ i, P i (c i)) = ⨅ i, pulled g (P i (c i)) := by
    simpa only [pulled_eq_imageSubobject] using (preservesIntersection_iff U).mp hp g
  obtain ⟨hf, -⟩ := h.universal_iInf_of_geometric ha hg he c (fun _ _ _ x ↦ hcomp x)
  apply isVectorBundleOfRank_of_flat_of_geometric hf
  intro K _ _ x
  obtain ⟨r, s, hr, hs, hrs⟩ := h.exists_ranks_at_field ha hg he c x
  rw [← hcomp x] at hr
  have := eq_of_isVectorBundleOfRank hr ((isVectorBundleOfRank _ n).prop_of_iso
    (pulledIso x _ (hm x)) (isVectorBundleOfRank_pullback x hn))
  rwa [show s = k by omega] at hs

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
