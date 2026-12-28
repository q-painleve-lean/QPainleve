/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Strict
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Exact
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Index

/-! # Index defect of a map preserving a family of subspaces -/

public section

open LinearMap Module Function

namespace Submodule

section DivisionRing

variable {ι K M N : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N]

/-- Strictness means that the finite product of the image defects has rank zero. -/
theorem finrank_image_defect_eq_zero_iff (P : ι → Submodule K M) (Q : ι → Submodule K N)
    (f : M →ₗ[K] N) (h : ∀ i, (P i).map f ≤ Q i)
    [FiniteDimensional K (∀ i, ((Q i).comap (LinearMap.range f).subtype).Subquotient
      ((P i).map f.rangeRestrict))] :
    finrank K (∀ i, ((Q i).comap (LinearMap.range f).subtype).Subquotient
      ((P i).map f.rangeRestrict)) = 0 ↔ f.IsStrict P Q := by
  let L := LinearMap.range f
  have hi := f.map_rangeRestrict_le_comap_subtype h
  rw [Subquotient.finrank_pi_eq_zero_iff hi,
    LinearMap.isStrict_iff_range_inf_le (fun i ↦ map_le_iff_le_comap.mp (h i)),
    le_antisymm_iff, and_iff_right hi, Pi.le_def]
  apply forall_congr'
  intro i
  rw [← map_le_map_iff_of_injective L.injective_subtype, map_comap_eq,
    range_subtype, ← Submodule.map_comp]
  rfl

end DivisionRing

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (P : ι → Submodule K M) (Q : ι → Submodule K N) (f : M →ₗ[K] N)
    (h : ∀ i, (P i).map f ≤ Q i)
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (P i)))]
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ mkQ (P i)))]
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (Q i)))]

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "T" => (LinearMap.pi fun i ↦
  mkQ (comap (Submodule.subtype (LinearMap.range f)) (Q i)))
local notation "R" => (LinearMap.pi fun i ↦ mkQ (map (LinearMap.rangeRestrict f) (P i)))

include h

/-- The diagonal of the image with the induced steps can have a larger
index than with the image steps. The discrepancy is finite even if neither
ambient module nor the spaces of principal parts are finite. -/
theorem diagonalIndex_ker_add_range :
    FiniteDimensional K (∀ i, ((Q i).comap (LinearMap.range f).subtype).Subquotient
        ((P i).map f.rangeRestrict)) ∧
    diagonalIndex P (ker f) + diagonalIndex Q (LinearMap.range f) = (D).index +
      finrank K (∀ i, ((Q i).comap (LinearMap.range f).subtype).Subquotient
        ((P i).map f.rangeRestrict)) := by
  let a := (ker f).subtype
  let b := f.rangeRestrict
  have he : Exact a b := by
    rw [LinearMap.exact_iff, ker_rangeRestrict, range_subtype]
  have hi := f.map_rangeRestrict_le_comap_subtype h
  have ht : FiniteDimensional K (ker T) := by
    let j := (LinearMap.range f).subtype
    let g := LinearMap.piMap fun i ↦ mapQ ((Q i).comap j) (Q i) j le_rfl
    exact finiteDimensional_ker₁_of_finiteDimensional_ker₂ (LinearMap.range f).injective_subtype
      (show g ∘ₗ T = (LinearMap.pi fun i ↦ mkQ (Q i)) ∘ₗ j from rfl)
  have hr : FiniteDimensional K (ker R) := by
    apply Submodule.finiteDimensional_of_le (show ker R ≤ ker T from ?_)
    rw [← Subquotient.piMap_factor_comp_pi_mkQ _ _ hi]
    exact ker_le_ker_comp _ _
  obtain ⟨hl, hc, hq⟩ := finite_pi_mkQ_of_exact P he (ker f).injective_subtype
    f.surjective_rangeRestrict
  refine ⟨Subquotient.finite_pi_of_le hi, ?_⟩
  rw [diagonalIndex_def, diagonalIndex_def,
    index_pi_mkQ_of_exact P he (ker f).injective_subtype f.surjective_rangeRestrict,
    Subquotient.index_pi_mkQ_eq_add_finrank hi, add_assoc]

/-- The diagonal index is additive exactly when the map is strict
on each step, i.e. every vector in the image lying in a target step has
a preimage in the corresponding source step. -/
theorem diagonalIndex_ker_add_range_eq_iff :
    diagonalIndex P (ker f) + diagonalIndex Q (LinearMap.range f) = (D).index ↔
      f.IsStrict P Q := by
  obtain ⟨hd, he⟩ := diagonalIndex_ker_add_range P Q f h
  rw [he, add_eq_left, Nat.cast_eq_zero, finrank_image_defect_eq_zero_iff P Q f h]

end Submodule
