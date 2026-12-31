/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Residue.Index
import QPainleve.LinearAlgebra.Quotient.Diagonal.Exact
import QPainleve.LinearAlgebra.Quotient.Diagonal.Reindex

/-! # Index losses for two possibly absent rows

The ambient indices label all possible conditions. The injection picks
out the conditions actually imposed. Either distinguished row can be
absent, in which case both sources satisfy its condition.
-/

public section

open LinearMap Module Function

namespace Submodule

variable {ι J K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    (P : J → Submodule K M) {v : ι → J} (hv : Injective v)
    (P₀ : ι → Submodule K M) (hP : P ∘ v = P₀)
    (S H : Submodule K M) (ht : ∀ j ∉ Set.range v, S ⊔ H ≤ P j)
    {a b : J} (hab : a ≠ b)
    (hh : H ≤ P a ⊓ P b) (hs : S ⊓ (P a ⊓ P b) = S ⊓ H)
    (hr : ∀ i, v i ≠ a → v i ≠ b → S.map (P₀ i).mkQ = H.map (P₀ i).mkQ)

local notation "T" => {i : ι // ¬ (v i = a ∨ v i = b)}
local notation "Q" => (fun i : T ↦ P₀ (Subtype.val i))
local notation "A" => (fun j ↦ comap (Submodule.subtype S) (P j))
local notation "C" => (fun j ↦ comap (Submodule.subtype H) (P j))
local notation "D" => LinearMap.pi fun i ↦ mkQ (comap (Submodule.subtype S) (P₀ i))
local notation "B" => A a ⊔ A b
local notation "F" => LinearMap.pi fun i : T ↦ mkQ (comap (Submodule.subtype H) (Q i))

include hv hP ht hab hh hs hr

/-- At fixed residue images, the two losses and both defects of the
remaining diagonal are finite. The upper bound is attained exactly when
the comparison space lies in the source and the induced pair covers it. -/
theorem finite_and_diagonalIndex_eq_sub_sub_of_injective
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ (P₀ i).mkQ))]
    [FiniteDimensional K ((∀ i, S ⧸ (P₀ i).comap S.subtype) ⧸ range D)] :
    FiniteDimensional K (ker F) ∧
    FiniteDimensional K ((∀ i : T, H ⧸ (Q i).comap H.subtype) ⧸ range F) ∧
    FiniteDimensional K (H ⧸ S.comap H.subtype) ∧ FiniteDimensional K (S ⧸ (B)) ∧
    diagonalIndex P₀ S = diagonalIndex Q H - finrank K (H ⧸ S.comap H.subtype) -
      finrank K (S ⧸ (B)) ∧
    (diagonalIndex P₀ S = diagonalIndex Q H ↔
      H ≤ S ∧ S ⊓ P a ⊔ S ⊓ P b = S) := by
  subst P₀
  let p (j : J) := ¬ (j = a ∨ j = b)
  have hc (j) (hj : ¬p j) : H ≤ P j := by
    rcases not_not.mp hj with rfl | rfl
    · exact hh.trans inf_le_left
    · exact hh.trans inf_le_right
  have hk : FiniteDimensional K
      (ker (LinearMap.pi fun i : T ↦ ((P (v i.val)).comap H.subtype).mkQ)) := by
    erw [ker_pi_mkQ_comap_subtype_eq (P ∘ v) H (p ∘ v) (fun i ↦ hc (v i))]
    exact finiteDimensional_ker_pi_mkQ_comap (P ∘ v) H.injective_subtype
  have hQ (j) (hj : j ∉ Set.range v) : H ≤ P j := le_sup_right.trans (ht j hj)
  have hS (j) (hj : j ∉ Set.range v) : S ≤ P j := le_sup_left.trans (ht j hj)
  obtain ⟨-, hfin, hi⟩ :=
    ker_eq_and_finite_cokernel_iff_and_diagonalIndex_of_injective P hv S hS
  have := hfin.mp (by assumption)
  have he (j) (ha : j ≠ a) (hb : j ≠ b) : S.map (P j).mkQ = H.map (P j).mkQ := by
    by_cases hj : j ∈ Set.range v
    · obtain ⟨i, rfl⟩ := hj
      exact hr i ha hb
    · rw [map_mkQ_eq_bot_iff.mpr (hS j hj), map_mkQ_eq_bot_iff.mpr (hQ j hj)]
  let f : T → Subtype p := Subtype.map v (fun _ h ↦ h)
  have ht' (j : Subtype p) (hj : j ∉ Set.range f) : H ≤ P j.val := by
    refine hQ _ ?_
    rintro ⟨i, hi⟩
    exact hj ⟨⟨i, hi.symm ▸ j.prop⟩, Subtype.ext hi⟩
  obtain ⟨hker, hcok, hidx⟩ :=
    ker_eq_and_finite_cokernel_iff_and_diagonalIndex_of_injective
      (fun j : Subtype p ↦ P j.val) (v := f) (Subtype.map_injective _ hv) H ht'
  have hk' : FiniteDimensional K (ker (LinearMap.pi fun j : Subtype p ↦ (C j.val).mkQ)) := by
    erw [← hker]
    exact hk
  obtain ⟨h₁, h₂, h₃⟩ :=
    (finite_quotient_range_pi_mkQ_iff_of_map_mkQ_eq P S H hs he hab).mp inferInstance
  refine ⟨hk, hcok.mpr h₃, h₂, h₁, ?_⟩
  erw [hi, hidx]
  exact ⟨(finite_and_diagonalIndex_eq_sub_sub_of_map_mkQ_eq P S H hab hs he).2,
    diagonalIndex_eq_iff_of_map_mkQ_eq P S H hab hs he⟩

end Submodule
