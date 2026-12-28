/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Range
public import TauCeti.Algebra.Module.Filtration.Basic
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
  have hi : (fun i ↦ (P i).map f.rangeRestrict) ≤
      (fun i ↦ (Q i).comap (LinearMap.range f).subtype) :=
    fun i ↦ f.map_rangeRestrict_le_comap_subtype_iff.mpr (h i)
  rw [Subquotient.finrank_pi_eq_zero_iff hi,
    LinearMap.isStrict_iff_range_inf_le (fun i ↦ map_le_iff_le_comap.mp (h i)),
    le_antisymm_iff, and_iff_right hi, Pi.le_def]
  apply forall_congr'
  intro i
  rw [← map_le_map_iff_of_injective L.injective_subtype, map_comap_eq,
    range_subtype, ← Submodule.map_comp]
  rfl

/-- The product of image defects is finite dimensional as soon as the
source diagonal has finite cokernel and the target has finite kernel. -/
theorem finite_image_defect (P : ι → Submodule K M) (Q : ι → Submodule K N)
    (f : M →ₗ[K] N) (h : ∀ i, (P i).map f ≤ Q i)
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ mkQ (P i)))]
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (Q i)))] :
    FiniteDimensional K (∀ i, ((Q i).comap (LinearMap.range f).subtype).Subquotient
      ((P i).map f.rangeRestrict)) := by
  have := finiteDimensional_ker_pi_mkQ_comap Q (LinearMap.range f).injective_subtype
  have := finiteDimensional_coker_pi_mkQ_map P f.surjective_rangeRestrict
  exact Subquotient.finite_pi_of_le
    (P := fun i ↦ (P i).map f.rangeRestrict)
    (Q := fun i ↦ (Q i).comap (LinearMap.range f).subtype)
    fun i ↦ f.map_rangeRestrict_le_comap_subtype_iff.mpr (h i)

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
index than with the image steps. The correction is the rank of the
product of the defects at each step. -/
theorem diagonalIndex_ker_add_range :
    diagonalIndex P (ker f) + diagonalIndex Q (LinearMap.range f) = (D).index +
      finrank K (∀ i, ((Q i).comap (LinearMap.range f).subtype).Subquotient
        ((P i).map f.rangeRestrict)) := by
  let a := (ker f).subtype
  let b := f.rangeRestrict
  have he : Exact a b := by
    rw [LinearMap.exact_iff, ker_rangeRestrict, range_subtype]
  have hi : (fun i ↦ (P i).map f.rangeRestrict) ≤
      (fun i ↦ (Q i).comap (LinearMap.range f).subtype) :=
    fun i ↦ f.map_rangeRestrict_le_comap_subtype_iff.mpr (h i)
  have ht := finiteDimensional_ker_pi_mkQ_comap Q (LinearMap.range f).injective_subtype
  have hr : FiniteDimensional K (ker R) := by
    apply Submodule.finiteDimensional_of_le (show ker R ≤ ker T from ?_)
    rw [← Subquotient.piMap_factor_comp_pi_mkQ _ _ hi]
    exact ker_le_ker_comp _ _
  obtain ⟨hl, hc, hq⟩ := finite_pi_mkQ_of_exact P he (ker f).injective_subtype
    f.surjective_rangeRestrict
  rw [diagonalIndex_def, diagonalIndex_def,
    index_pi_mkQ_of_exact P he (ker f).injective_subtype f.surjective_rangeRestrict,
    Subquotient.index_pi_mkQ_eq_add_finrank hi, add_assoc]

/-- The diagonal index is additive exactly when the map is strict
on each step, i.e. every vector in the image lying in a target step has
a preimage in the corresponding source step. -/
theorem diagonalIndex_ker_add_range_eq_iff :
    diagonalIndex P (ker f) + diagonalIndex Q (LinearMap.range f) = (D).index ↔
      f.IsStrict P Q := by
  have := finite_image_defect P Q f h
  rw [diagonalIndex_ker_add_range P Q f h, add_eq_left, Nat.cast_eq_zero,
    finrank_image_defect_eq_zero_iff P Q f h]

end Submodule
