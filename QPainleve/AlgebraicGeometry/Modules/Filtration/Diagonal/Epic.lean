/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.Kernel
import QPainleve.AlgebraicGeometry.VectorBundle.Zero

/-! # The expected kernel rank at cuts with bundle obstruction -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]

namespace Filtration

variable {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

include ha hg

local notation "cut" c:arg => fun i ↦ P i (c i)

/-- The interval computation recovers the kernel as a bundle whenever
the obstruction is a bundle. In particular its rank is nonnegative
before truncation. -/
theorem HasDiagonalIndex.exists_rank_of_cokernel [Nonempty Y]
    (h : HasDiagonalIndex P d e) (c : I → ℤ) {k : ℕ}
    (hk : isVectorBundleOfRank Y k (cokernel (quotientDiagonal (cut c)))) :
    ∃ n : ℕ, isVectorBundleOfRank Y n (⨅ i, P i (c i) : Subobject M) ∧
      (n : ℤ) - k = e - ∑ i, c i * (d i : ℤ) := by
  obtain ⟨b, hb⟩ := h.exists_uniform_interval ha hg
  let l := c ⊓ fun _ ↦ -(b : ℤ)
  have hl : l ≤ c := inf_le_left
  obtain ⟨r, s, hr, hs, he⟩ := hb c l hl inf_le_right
  have := hr.epi
  let u : (cut c) ≤ (cut l) := fun i ↦ ha i (hl i)
  have hk' := (isVectorBundleOfRank Y k).prop_of_iso
    (intervalRestrictionCokernelIso u).symm hk
  obtain ⟨n, hn, hnk⟩ := exists_isVectorBundleOfRank_kernel_of_cokernel
    (intervalRestriction u) hr.rank hs hk'
  exact ⟨n, (isVectorBundleOfRank Y n).prop_of_iso (intervalRestrictionKernelIso u).symm hn,
    hnk.trans he⟩

/-- On a nonempty scheme the exact integer rank difference holds
globally without a common bound on the auxiliary cuts. -/
theorem HasLocalDiagonalIndex.exists_rank_of_cokernel [Nonempty Y]
    (h : HasLocalDiagonalIndex P d e) (c : I → ℤ) {k : ℕ}
    (hk : isVectorBundleOfRank Y k (cokernel (quotientDiagonal (cut c)))) :
    ∃ n : ℕ, isVectorBundleOfRank Y n (⨅ i, P i (c i) : Subobject M) ∧
      (n : ℤ) - k = e - ∑ i, c i * (d i : ℤ) := by
  have aux (j : Y.affineCover.I₀) [Nonempty (Y.affineCover.X j)] :
      ∃ n : ℕ, isVectorBundleOfRank (Y.affineCover.X j) n
        (⨅ i, pulled (Y.affineCover.f j) (P i (c i)) : Subobject _) ∧
        (n : ℤ) - k = e - ∑ i, c i * (d i : ℤ) := by
    let f := Y.affineCover.f j
    have hk' := (isVectorBundleOfRank _ k).prop_of_iso (pulledDiagonalCokernelIso (cut c) f)
      (isVectorBundleOfRank_pullback f hk)
    exact (hasLocalDiagonalIndex_iff.mp h f).exists_rank_of_cokernel
      (fun i ↦ (pulled_mono f).comp_antitone (ha i))
      (fun i n ↦ isVectorBundleOfRank_pulledCokernel f
        (ha i (Int.le_add_one (le_refl n))) (by infer_instance) (hg i n)) c hk'
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x, -⟩ := Y.affineCover.covers y
  have : Nonempty (Y.affineCover.X (Y.affineCover.idx y)) := ⟨x⟩
  obtain ⟨n, -, hn⟩ := aux (Y.affineCover.idx y)
  refine ⟨n, isVectorBundleOfRank_iInf_of_forall_openCover (U := cut c) Y.affineCover
    (fun j ↦ ?_), hn⟩
  cases isEmpty_or_nonempty (Y.affineCover.X j) with
  | inl he => exact isVectorBundleOfRank_of_isEmpty
  | inr hne =>
    obtain ⟨m, hm, he⟩ := aux j
    rw [show n = m by omega]
    simpa only [pulled_eq_imageSubobject] using hm

omit ha hg in
private theorem rank_of_index {N : Y.Modules} {r : ℤ} {k : ℕ}
    (h : Nonempty Y → ∃ n : ℕ, isVectorBundleOfRank Y n N ∧ (n : ℤ) - k = r) :
    isVectorBundleOfRank Y (r + (k : ℤ)).toNat N := by
  cases isEmpty_or_nonempty Y with
  | inl he => exact isVectorBundleOfRank_of_isEmpty
  | inr hne =>
    obtain ⟨n, hn, he⟩ := h hne
    convert hn using 1
    omega

/-- A bundle obstruction of rank `k` contributes `k` to the intersection rank. -/
theorem HasDiagonalIndex.rank_of_cokernel (h : HasDiagonalIndex P d e)
    (c : I → ℤ) {k : ℕ}
    (hk : isVectorBundleOfRank Y k (cokernel (quotientDiagonal (cut c)))) :
    isVectorBundleOfRank Y (e - ∑ i, c i * (d i : ℤ) + (k : ℤ)).toNat
      (⨅ i, P i (c i) : Subobject M) := by
  exact rank_of_index fun _ ↦ h.exists_rank_of_cokernel ha hg c hk

/-- A bundle obstruction of rank `k` contributes `k` to the expected
intersection rank, with only local index witnesses. -/
theorem HasLocalDiagonalIndex.rank_of_cokernel (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) {k : ℕ}
    (hk : isVectorBundleOfRank Y k (cokernel (quotientDiagonal (cut c)))) :
    isVectorBundleOfRank Y (e - ∑ i, c i * (d i : ℤ) + (k : ℤ)).toNat
      (⨅ i, P i (c i) : Subobject M) := by
  exact rank_of_index fun _ ↦ h.exists_rank_of_cokernel ha hg c hk

/-- Raising the cut subtracts the ranks of the intervening grades
provided that the new diagonal is still epic. -/
theorem HasDiagonalIndex.rank_of_epi (h : HasDiagonalIndex P d e)
    (c : I → ℤ) (hc : Epi (quotientDiagonal (fun i ↦ P i (c i)))) :
    HasDiagonalRank (fun i ↦ P i (c i)) (e - ∑ i, c i * (d i : ℤ)).toNat := by
  refine ⟨hc, ?_⟩
  simpa using h.rank_of_cokernel ha hg c
    (isVectorBundleOfRank_of_isZero (isZero_cokernel_of_epi _))

/-- Local witnesses suffice on an arbitrary base. The formula applies
to each epic cut, irrespective of how low the local witnesses are. -/
theorem HasLocalDiagonalIndex.rank_of_epi (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) (hc : Epi (quotientDiagonal (fun i ↦ P i (c i)))) :
    HasDiagonalRank (fun i ↦ P i (c i)) (e - ∑ i, c i * (d i : ℤ)).toNat := by
  refine ⟨hc, ?_⟩
  simpa using h.rank_of_cokernel ha hg c
    (isVectorBundleOfRank_of_isZero (isZero_cokernel_of_epi _))

end Filtration
end AlgebraicGeometry.Scheme.Modules
