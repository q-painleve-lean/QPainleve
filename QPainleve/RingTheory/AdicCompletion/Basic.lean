/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic

/-! # Extensionality of precision-preserving maps on completions -/

public section

open AdicCompletion

variable {S T M N : Type*} [CommRing S] [CommRing T] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module T N] {I : Ideal S} {J : Ideal T}

/-- To compare two outputs at a completed input, one may choose a representative
of that input separately at each precision. -/
theorem AdicCompletion.ext_of_val_mk (x : AdicCompletion I M)
    {u v : AdicCompletion J N}
    (h : ∀ n y, x.val n = Submodule.Quotient.mk y → u.val n = v.val n) : u = v := by
  apply AdicCompletion.ext
  intro n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  exact h n y hy.symm

/-- Two maps of completions preserving every precision agree if they
agree on the original module. -/
theorem AdicCompletion.ext_of_val_eq {g h : AdicCompletion I M → AdicCompletion J N}
    (hg : ∀ n x y, x.val n = y.val n → (g x).val n = (g y).val n)
    (hh : ∀ n x y, x.val n = y.val n → (h x).val n = (h y).val n)
    (e : ∀ x, g (of I M x) = h (of I M x)) : g = h := by
  funext x
  apply AdicCompletion.ext_of_val_mk x
  intro n y hy
  rw [hg n x (of I M y) hy, hh n x (of I M y) hy, e]
