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
source diagonal has finite cokernel and the target steps restricted to
the range have finite intersection. -/
theorem finite_image_defect (P : ι → Submodule K M) (Q : ι → Submodule K N)
    (f : M →ₗ[K] N) (h : ∀ i, (P i).map f ≤ Q i)
    [FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ mkQ (P i)))]
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦
      mkQ ((Q i).comap (LinearMap.range f).subtype)))] :
    FiniteDimensional K (∀ i, ((Q i).comap (LinearMap.range f).subtype).Subquotient
      ((P i).map f.rangeRestrict)) := by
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

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))
include h

/-- For a surjection, enlarging the image steps adds the total dimension
of the local defects to the sum of the kernel and quotient indices. -/
theorem diagonalIndex_ker_add_of_surjective (hf : Surjective f)
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ (Q i)))] :
    diagonalIndex P (ker f) + (LinearMap.pi fun i ↦ mkQ (Q i)).index =
      (D).index + finrank K (∀ i, (Q i).Subquotient ((P i).map f)) := by
  have he := LinearMap.exact_subtype_ker_map f
  have hi : (fun i ↦ (P i).map f) ≤ Q := h
  have hr : FiniteDimensional K (ker (LinearMap.pi fun i ↦ mkQ ((P i).map f))) := by
    apply Submodule.finiteDimensional_of_le (show _ ≤
      ker (LinearMap.pi fun i ↦ mkQ (Q i)) from ?_)
    rw [← Subquotient.piMap_factor_comp_pi_mkQ _ _ hi]
    exact ker_le_ker_comp _ _
  obtain ⟨hl, hc, hq⟩ := finite_pi_mkQ_of_exact P he (ker f).injective_subtype hf
  rw [diagonalIndex_def, index_pi_mkQ_of_exact P he (ker f).injective_subtype hf,
    Subquotient.index_pi_mkQ_eq_add_finrank hi, add_assoc]

variable [FiniteDimensional K (ker (LinearMap.pi fun i ↦
      mkQ ((Q i).comap (LinearMap.range f).subtype)))]

/-- The diagonal of the image with the induced steps can have a larger
index than with the image steps. The correction is the rank of the
product of the defects at each step. -/
theorem diagonalIndex_ker_add_range :
    diagonalIndex P (ker f) + diagonalIndex Q (LinearMap.range f) = (D).index +
      finrank K (∀ i, ((Q i).comap (LinearMap.range f).subtype).Subquotient
        ((P i).map f.rangeRestrict)) := by
  rw [diagonalIndex_def Q, ← LinearMap.ker_rangeRestrict f]
  exact diagonalIndex_ker_add_of_surjective P _ f.rangeRestrict
    (fun i ↦ f.map_rangeRestrict_le_comap_subtype_iff.mpr (h i)) f.surjective_rangeRestrict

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
