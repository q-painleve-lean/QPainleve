/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Exact.Coprod

/-! # The open weight interval and the image of a submodule -/

public section

open CategoryTheory Limits LinearMap

universe u

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type*} [Ring R] {S : ShortComplex (ModuleCat.{u} R)}

/-- In a short exact sequence, the first term has strictly intermediate
weight precisely when the image is nonzero and proper, provided the weights
add and positivity detects nonzero outer terms. -/
theorem mem_Ioo_iff_range (hS : S.ShortExact) {B : Type*}
    [AddCommMonoid B] [PartialOrder B] [IsOrderedCancelAddMonoid B] {a b c : B} (he : b = a + c)
    (ha : 0 < a ↔ ¬IsZero S.X₁) (hc : 0 < c ↔ ¬IsZero S.X₃) :
    a ∈ Set.Ioo 0 b ↔ range S.f.hom ≠ ⊥ ∧ range S.f.hom ≠ ⊤ := by
  have hf := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hg := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  rw [he, Set.mem_Ioo, lt_add_iff_pos_right, ha, hc, ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton,
    (LinearEquiv.ofInjective S.f.hom hf).toEquiv.subsingleton_congr,
    ← (hex.linearEquivOfSurjective hg).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot, Submodule.Quotient.subsingleton_iff]

end CategoryTheory.ShortComplex.ShortExact
