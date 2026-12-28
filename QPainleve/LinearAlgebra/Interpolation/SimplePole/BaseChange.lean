/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Interpolation.SimplePole.Pencil

/-!
# Base change of the common interpolation chart

The determinant unit condition is equivalent to interpolation over every
field above the base ring, and then interpolation works after every change
of scalars. The node matrix commutes with all such specializations.
-/

public noncomputable section

open Matrix
open scoped Matrix

universe u

namespace QPainleve.SimplePole

variable {R : Type u} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    {C : Matrix I I R} (z : I → R)

section Change

variable {S : Type*} [CommRing S] (φ : R →+* S) (hC : IsUnit C.det)
include hC

/-- The polar coefficient matrix specializes even along nonflat maps. -/
theorem map_nodeMatrix :
    φ.mapMatrix (nodeMatrix C z) = nodeMatrix (φ.mapMatrix C) (φ ∘ z) := by
  have h : IsUnit (φ.mapMatrix C).det := by
    rw [← RingHom.map_det]
    exact hC.map φ
  rw [eq_nodeMatrix_iff _ h, ← map_mul, mul_nodeMatrix z hC, map_mul]
  exact congrArg (· * φ.mapMatrix C) (Matrix.diagonal_map (map_zero φ))

/-- Specializing the rows, nodes and spectral coordinates specializes the pencil. -/
theorem map_pencil (x y : R) :
    φ.mapMatrix (pencil C z x y) = pencil (φ.mapMatrix C) (φ ∘ z) (φ x) (φ y) := by
  rw [pencil_def, pencil_def, map_sub, ← map_nodeMatrix z φ hC]
  ext i j
  simp [Matrix.one_apply, apply_ite φ]

/-- The common chart remains a chart over every commutative algebra. -/
theorem bijective_atInfinity_map :
    Function.Bijective (atInfinity (rowKernel (φ.mapMatrix C)) (φ ∘ z)) := by
  have h : IsUnit (φ.mapMatrix C).det := by
    rw [← RingHom.map_det]
    exact hC.map φ
  exact bijective_atInfinity_rowKernel (φ ∘ z) h

end Change

/-- Invertibility is detected by the intersections in field-valued fibres. -/
theorem isUnit_det_iff_forall_iInf_rowKernel :
    IsUnit C.det ↔ ∀ (K : Type u) [Field K] (φ : R →+* K),
      (⨅ i, rowKernel (φ.mapMatrix C) i) = ⊥ := by
  constructor
  · intro h K _ φ
    rw [iInf_rowKernel_eq_bot_iff, ← RingHom.map_det]
    exact h.map φ
  · intro h
    by_contra hn
    obtain ⟨m, hm, hc⟩ := exists_max_ideal_of_mem_nonunits hn
    let := Ideal.Quotient.field m
    have hu := iInf_rowKernel_eq_bot_iff.mp (h _ (Ideal.Quotient.mk m))
    rw [← RingHom.map_det, isUnit_iff_ne_zero] at hu
    exact hu (Ideal.Quotient.eq_zero_iff_mem.mpr hc)

/-- Over an arbitrary ring, the determinant test is precisely universal
interpolation with a prescribed value at infinity. -/
theorem isUnit_det_iff_forall_bijective_atInfinity :
    IsUnit C.det ↔ ∀ (S : Type u) [CommRing S] (φ : R →+* S),
      Function.Bijective (atInfinity (rowKernel (φ.mapMatrix C)) (φ ∘ z)) := by
  refine ⟨fun h _ _ φ ↦ bijective_atInfinity_map z φ h, fun h ↦
    isUnit_det_iff_forall_iInf_rowKernel.mpr fun K _ φ ↦ ?_⟩
  exact (bijective_atInfinity_rowKernel_iff _).mp (h K φ)

end QPainleve.SimplePole
