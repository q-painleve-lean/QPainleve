/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Orbit.Basic
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-! # Exhaustive filtrations shifted by a diagonal operator -/

public section

open Finsupp

namespace Submodule

/-- On a diagonal module with unit eigenvalues every step of an exhaustive
filtration shifted by a nonzero degree is the whole module. -/
theorem eq_top_of_diagonal_shift_step {J R : Type*} [Semiring R]
    {T : (J →₀ R) → (J →₀ R)} {F : ℤ → Submodule R (J →₀ R)} {b : ℤ}
    (hT : ∀ j, ∃ u : Rˣ, T (single j 1) = (u : R) • single j 1)
    (hpos : 0 < b → ∀ n x, x ∈ F n → T x ∈ F (n + b))
    (hneg : b < 0 → ∀ n x, T x ∈ F (n + b) → x ∈ F n)
    (ha : Antitone F) (hex : ⨆ n, F n = ⊤) (hb : b ≠ 0) (m : ℤ) :
    F m = ⊤ := by
  apply eq_top_iff.mpr
  rw [← supported_univ, supported_eq_span_single, span_le]
  rintro _ ⟨j, _, rfl⟩
  obtain ⟨n, hn⟩ := (mem_iSup_of_directed _ ha.directed_le (x := single j 1)).mp
    (by rw [hex]; exact mem_top)
  obtain ⟨u, hu⟩ := hT j
  exact mem_of_one_sided_shift (T := T) hpos hneg ha hb hn u hu m

end Submodule
