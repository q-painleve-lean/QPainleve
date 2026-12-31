/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.BaseChange
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Line
public import QPainleve.RingTheory.Spectrum.Prime.AcyclicLocus.Geometric

/-! # Fibrewise tests for a pairing with an invertible module -/

public section

open Function Module TensorProduct

universe u

namespace LinearMap

variable {R : Type u} {L V W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [Module.Invertible R L] [Module.Finite R V] [Module.Finite R W] [Projective R W]

/-- A pairing with a line identifies its tensor product with the target
exactly when evaluation at every nonzero vector of every geometric fibre is bijective.
Only the target needs to be projective among the two modules being compared. -/
theorem bijective_lift_iff_forall_bijective_baseChange₂
    (b : L →ₗ[R] V →ₗ[R] W) :
    Bijective (TensorProduct.lift b) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], ∀ x : K ⊗[R] L, x ≠ 0 →
        Bijective (b.baseChange₂ K x) := by
  rw [bijective_iff_forall_geometric]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [← bijective_lift_baseChange₂_iff]
  have h : finrank K (K ⊗[R] L) = 1 := Invertible.finrank_eq_one _ _
  constructor
  · intro hb x hx
    exact (bijective_lift_iff_of_finrank_eq_one _ h hx).mp hb
  · intro hb
    have := Module.nontrivial_of_finrank_pos (show 0 < finrank K (K ⊗[R] L) by simp [h])
    obtain ⟨x, hx⟩ := exists_ne (0 : K ⊗[R] L)
    exact (bijective_lift_iff_of_finrank_eq_one _ h hx).mpr (hb x hx)

end LinearMap
