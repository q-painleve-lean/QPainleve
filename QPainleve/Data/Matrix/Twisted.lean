/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Mul

/-! # Twisted Leibniz identities for rectangular matrices -/

public section

/-- Twisted Leibniz rule for rectangular matrices without a multiplicative identity. -/
theorem Matrix.twisted_sub_mul {S m n l : Type*} [NonUnitalRing S]
    [Fintype m] [Fintype n] [Fintype l]
    {F : Type*} [FunLike F S S] [NonUnitalRingHomClass F S S]
    (σ : F) (A : Matrix m m S) (B : Matrix n n S) (C : Matrix l l S)
    (G : Matrix m n S) (H : Matrix n l S) :
    A * (G * H).map σ - G * H * C =
      (A * G.map σ - G * B) * H.map σ + G * (B * H.map σ - H * C) := by
  simp only [Matrix.map_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    sub_add_sub_cancel]
