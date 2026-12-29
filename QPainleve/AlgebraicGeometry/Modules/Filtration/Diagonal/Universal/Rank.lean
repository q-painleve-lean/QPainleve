/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Rank.Bound
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Universal.Basic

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

omit he in
/-- An obstruction bundle determines the intersection rank and gives preservation
under arbitrary pullback without requiring exhaustive filtrations. -/
theorem universal_iInf_rank_of_cokernel {n k : ℕ} (hnk : (n : ℤ) - k = χ)
    (hk : isVectorBundleOfRank Y k (cokernel (Δ))) :
    PreservesIntersection U ∧ isVectorBundleOfRank Y n (⨅ i, P i (c i) : Subobject M) := by
  have hf := isFlatOver_of_isFiniteLocallyFree (𝟙 Y) (isVectorBundleOfRank_iff.mp hk).choose
  refine ⟨preservesIntersection_of_flat_cokernel_quotientDiagonal U hf, ?_⟩
  have hr := h.rank_of_cokernel ha hg c hk
  rwa [show (χ + (k : ℤ)).toNat = n by omega] at hr

/-- An obstruction bundle is equivalent to a universal intersection of
the corresponding rank, also when both ranks are positive. Preservation of
the intersection already implies monicity of its pulled-back inclusion. -/
theorem isVectorBundleOfRank_cokernel_iff_universal_iInf_rank {n k : ℕ}
    (hnk : (n : ℤ) - k = χ) :
    isVectorBundleOfRank Y k (cokernel (Δ)) ↔
      PreservesIntersection U ∧
        isVectorBundleOfRank Y n (⨅ i, P i (c i) : Subobject M) := by
  refine ⟨h.universal_iInf_rank_of_cokernel ha hg c hnk, ?_⟩
  rintro ⟨hp, hn⟩
  have hcomp {T : Scheme.{u}} (g : T ⟶ Y) :
      pulled g (⨅ i, P i (c i)) = ⨅ i, pulled g (P i (c i)) := by
    simpa only [pulled_eq_imageSubobject] using (preservesIntersection_iff U).mp hp g
  obtain ⟨hf, _, hm⟩ := h.universal_iInf_of_geometric ha hg he c (fun _ _ _ x ↦ hcomp x)
  apply h.isVectorBundleOfRank_cokernel_of_geometric_rank ha hg he c hnk hf
  intro K _ _ x
  rw [← hcomp x]
  exact (isVectorBundleOfRank _ n).prop_of_iso
    (pulledIso x _ (hm x)) (isVectorBundleOfRank_pullback x hn)

end AlgebraicGeometry.Scheme.Modules.Filtration.HasLocalDiagonalIndex
