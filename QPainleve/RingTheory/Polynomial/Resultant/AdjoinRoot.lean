/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.AdjoinRoot
import QPainleve.RingTheory.Polynomial.Resultant.Linear
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-! # Norms of linear forms on monic polynomial quotients -/

public noncomputable section

open Polynomial

/-- The norm of an arbitrary linear form on a monic polynomial quotient is
homogeneous evaluation, with no invertibility requirement on its coefficients. -/
theorem AdjoinRoot.norm_mk_C_mul_X_add_C {S : Type*} [CommRing S] {g : S[X]}
    (hg : g.Monic) (u v : S) :
    Algebra.norm S (AdjoinRoot.mk g (C u * X + C v)) =
      ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * (-u) ^ (g.natDegree - i) * v ^ i := by
  rw [AdjoinRoot.norm_mk_eq_resultant_of_natDegree_le hg (n := 1) natDegree_linear_le,
    resultant_C_mul_X_add_C_right]
