/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Group.Pi.Units

/-!
# Bijections assembled from rectangular blocks
-/

public section

namespace Matrix

variable {ι κ A B : Type*} {m m' : ι → Type*} {n n' : κ → Type*}

/-- Two matrices on dependent sums agree exactly when all their rectangular blocks agree. -/
theorem eq_iff_submatrix_eq {X Y : Matrix (Σ i, m i) (Σ j, n j) A} :
    X = Y ↔ ∀ i j, X.submatrix (Sigma.mk i) (Sigma.mk j) =
      Y.submatrix (Sigma.mk i) (Sigma.mk j) := by
  constructor
  · rintro rfl i j
    rfl
  · intro h
    ext ⟨i, s⟩ ⟨j, t⟩
    exact Matrix.ext_iff.mpr (h i j) s t

/-- Extend a family of bijections on rectangular blocks to a bijection on
matrices with independent block conditions. No finiteness is required. -/
theorem bijOn_of_submatrix
    {F : Matrix (Σ i, m i) (Σ j, n j) A → Matrix (Σ i, m' i) (Σ j, n' j) B}
    {f : ∀ i j, Matrix (m i) (n j) A → Matrix (m' i) (n' j) B}
    {s : ∀ i j, Set (Matrix (m i) (n j) A)} {t : ∀ i j, Set (Matrix (m' i) (n' j) B)}
    (h : ∀ X i j, (F X).submatrix (Sigma.mk i) (Sigma.mk j) =
      f i j (X.submatrix (Sigma.mk i) (Sigma.mk j)))
    (hb : ∀ i j, Set.BijOn (f i j) (s i j) (t i j)) :
    Set.BijOn F {X | ∀ i j, X.submatrix (Sigma.mk i) (Sigma.mk j) ∈ s i j}
      {Y | ∀ i j, Y.submatrix (Sigma.mk i) (Sigma.mk j) ∈ t i j} := by
  refine ⟨fun X hx i j ↦ ?_, ?_, ?_⟩
  · rw [h]
    exact (hb i j).mapsTo (hx i j)
  · intro X hx Y hy he
    apply eq_iff_submatrix_eq.mpr
    intro i j
    exact (hb i j).injOn (hx i j) (hy i j)
      (by rw [← h, ← h, he])
  · intro Y hy
    choose X hx he using fun i j ↦ (hb i j).surjOn (hy i j)
    let Z : Matrix (Σ i, m i) (Σ j, n j) A :=
      Matrix.of fun i j ↦ X i.1 j.1 i.2 j.2
    refine ⟨Z, fun i j ↦ hx i j, ?_⟩
    exact eq_iff_submatrix_eq.mpr fun i j ↦ (h Z i j).trans (he i j)

/-- A block diagonal sum of units is a unit. -/
theorem isUnit_blockDiagonal' {r : ι → Type*} {S : Type*} [Semiring S]
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (D : ∀ i, Matrix (r i) (r i) S) (h : ∀ i, IsUnit (D i)) :
    IsUnit (blockDiagonal' D) := by
  rw [← blockDiagonal'RingHom_apply]
  exact IsUnit.map _ (Pi.isUnit_iff.mpr h)

end Matrix
