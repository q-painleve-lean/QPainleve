/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Function

/-!
# Bijections assembled from rectangular blocks
-/

public section

namespace Matrix

variable {ι κ A B : Type*} {m m' : ι → Type*} {n n' : κ → Type*}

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
    ext ⟨i, a⟩ ⟨j, b⟩
    exact Matrix.ext_iff.mpr ((hb i j).injOn (hx i j) (hy i j)
      (by rw [← h, ← h, he])) a b
  · intro Y hy
    choose X hx he using fun i j ↦ (hb i j).surjOn (hy i j)
    let Z : Matrix (Σ i, m i) (Σ j, n j) A :=
      Matrix.of fun i j ↦ X i.1 j.1 i.2 j.2
    refine ⟨Z, fun i j ↦ hx i j, ?_⟩
    ext ⟨i, a⟩ ⟨j, b⟩
    exact Matrix.ext_iff.mpr ((h Z i j).trans (he i j)) a b

end Matrix
