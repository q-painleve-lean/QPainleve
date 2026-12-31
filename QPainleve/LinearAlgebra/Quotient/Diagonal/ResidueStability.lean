/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.ResidueIndex
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability

/-!
# Stability from maxima in families of subspaces with fixed residues

For the stability test, organize the invariant subspaces in classes with
the same residue images off two selected rows. In each class suppose a
split member contains the whole comparison space. The class containing the
ambient module needs special treatment: its maximum can be one, but a
proper subspace must then lose at least one.
-/

public section

open LinearMap Module

namespace Submodule

variable {ι Λ Γ K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    (A : Λ → Module.End K M) (P : ι → Submodule K M)
    {a b : ι} (hab : a ≠ b) (H : Γ → Submodule K M) (U : Γ → Set (Submodule K M))

local notation "T" => {i : ι // ¬ (i = a ∨ i = b)}
local notation "Q" => (fun i : T ↦ P (Subtype.val i))
local notation "F" => (fun t : Γ ↦ LinearMap.pi fun i : T ↦
  mkQ (Submodule.comap (Submodule.subtype (H t)) (Q i)))

include hab

/-- Stability is equivalent to finite losses and a nonpositive maximum
in every class missing the ambient module. Classes may overlap, and
the comparison subspaces need not themselves be invariant. -/
theorem isIndexStable_iff_of_map_mkQ_eq
    [Module.Finite K (ker (LinearMap.pi fun i ↦ (P i).mkQ))]
    [Module.Finite K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ))]
    (hi : diagonalIndex P ⊤ ≤ 1)
    (hinv : ∀ t, ∀ S ∈ U t, ∀ l, S ∈ (A l).invtSubmodule)
    (hcover : ∀ S : Submodule K M, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (A l).invtSubmodule) →
      ∃ t, S ∈ U t)
    (hs : ∀ t, ∀ S ∈ U t, S ⊓ (P a ⊓ P b) = S ⊓ H t)
    (hr : ∀ t, ∀ S ∈ U t, ∀ i, i ≠ a → i ≠ b → S.map (P i).mkQ = (H t).map (P i).mkQ)
    (hmax : ∀ t, ∃ S ∈ U t, H t ≤ S ∧ S ⊓ P a ⊔ S ⊓ P b = S)
    (htop : ∀ t, ⊤ ∈ U t → ∀ S ∈ U t, H t ≤ S → S ⊓ P a ⊔ S ⊓ P b = S → S = ⊤) :
    IsIndexStable A P ↔
      (∀ t, ∀ S ∈ U t, FiniteDimensional K (S ⧸ ((P a).comap S.subtype ⊔
        (P b).comap S.subtype)) ∧ FiniteDimensional K (H t ⧸ S.comap (H t).subtype)) ∧
      (∀ t, FiniteDimensional K ((∀ i : T, H t ⧸ (Q i).comap (H t).subtype) ⧸
        LinearMap.range (F t))) ∧
      ∀ t, ⊤ ∉ U t → diagonalIndex Q (H t) ≤ 0 := by
  have hh (t) : H t ≤ P a ⊓ P b := by
    obtain ⟨S, hS, hHS, -⟩ := hmax t
    rw [← inf_eq_right.mpr hHS, ← hs t S hS]
    exact inf_le_right
  have hk (t) : FiniteDimensional K (ker (F t)) := by
    have := finiteDimensional_ker_pi_mkQ_comap P (H t).injective_subtype
    refine Submodule.finiteDimensional_of_le
      (S₂ := ker (LinearMap.pi fun i ↦ ((P i).comap (H t).subtype).mkQ)) ?_
    simp only [ker_pi, ker_mkQ]
    refine le_iInf fun i ↦ ?_
    by_cases hi : i = a ∨ i = b
    · rw [comap_subtype_eq_top.mpr (show H t ≤ P i from by
        rcases hi with rfl | rfl
        · exact (hh t).trans inf_le_left
        · exact (hh t).trans inf_le_right)]
      exact le_top
    · exact iInf_le (fun j : T ↦ (P j.val).comap (H t).subtype) ⟨i, hi⟩
  constructor
  · intro h
    have hf (t) (S) (hS : S ∈ U t) := (h.finiteDefects.finite_of_invariant S (hinv t S hS)).2
    have he (t) (S) (hS : S ∈ U t) := by
      have := hk t
      exact (finite_quotient_range_pi_mkQ_iff_of_map_mkQ_eq P S (H t)
        (hs t S hS) (hr t S hS) hab).mp (hf t S hS)
    refine ⟨fun t S hS ↦ ⟨(he t S hS).1, (he t S hS).2.1⟩, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨S, hS, -⟩ := hmax t
      exact (he t S hS).2.2
    · have := hk t
      have hgreat := (isGreatest_diagonalIndex_image_iff_of_map_mkQ_eq P (H t) hab
        (U t) (hs t) (hr t) (hf t)).mpr (hmax t)
      obtain ⟨S, hS, e⟩ := hgreat.1
      rw [← e]
      exact h.nonpos (fun h ↦ ht (h ▸ hS)) (hinv t S hS)
  · rintro ⟨hl, hc, hn⟩
    rw [isIndexStable_iff]
    intro S hb ht hv
    obtain ⟨t, hS⟩ := hcover S hb ht hv
    have := hk t
    have hf (Y) (hY : Y ∈ U t) :=
      (finite_quotient_range_pi_mkQ_iff_of_map_mkQ_eq P Y (H t)
        (hs t Y hY) (hr t Y hY) hab).mpr
          ⟨(hl t Y hY).1, (hl t Y hY).2, hc t⟩
    have hgreat := (isGreatest_diagonalIndex_image_iff_of_map_mkQ_eq P (H t) hab
      (U t) (hs t) (hr t) hf).mpr (hmax t)
    have hfin := hf S hS
    have hle : diagonalIndex P S ≤ diagonalIndex Q (H t) := hgreat.2 ⟨S, hS, rfl⟩
    refine ⟨(finite_and_diagonalIndex_eq_sub_sub_of_map_mkQ_eq P S (H t) hab
      (hs t S hS) (hr t S hS)).1, hfin, ?_⟩
    by_cases h : ⊤ ∈ U t
    · obtain ⟨Y, hY, he⟩ := hgreat.1
      have hfinY := hf Y hY
      have hY' := (diagonalIndex_eq_iff_of_map_mkQ_eq P Y (H t) hab
        (hs t Y hY) (hr t Y hY)).mp he
      rw [htop t h Y hY hY'.1 hY'.2] at he
      have hne : diagonalIndex P S ≠ diagonalIndex Q (H t) := by
        intro e
        obtain ⟨h₁, h₂⟩ := (diagonalIndex_eq_iff_of_map_mkQ_eq P S (H t) hab
          (hs t S hS) (hr t S hS)).mp e
        exact ht (htop t h S hS h₁ h₂)
      omega
    · exact hle.trans (hn t h)

end Submodule
