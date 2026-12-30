/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-! # Object properties of cycles in an exact upper tail -/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Abelian C]

/-- If a property is closed under kernels of epimorphisms and holds for the terms
from degree `n` onwards, it holds for the cycles in degree `n` provided the complex
is bounded above and exact strictly above `n`. -/
theorem prop_cycles_of_isStrictlyLE (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ S : ShortComplex C, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁)
    {K : CochainComplex C ℤ} (b n : ℤ) [K.IsStrictlyLE b]
    (hKP : ∀ i, n ≤ i → P (K.X i)) (hex : ∀ i, n < i → K.ExactAt i) :
    P (K.cycles n) := by
  have above (i : ℤ) (hi : b < i) (h : P (K.X i)) : P (K.cycles i) := by
    have hz := K.isZero_of_isStrictlyLE b i hi
    exact P.prop_of_iso (hz.iso (hz.of_mono (K.iCycles i))) h
  induction n using Int.inductionOn' (b := b + 1) with
  | zero => exact above _ (by lia) (hKP _ le_rfl)
  | succ i hi _ => exact above _ (by lia) (hKP _ le_rfl)
  | pred i _ ih =>
    exact hP _ (K.shortExact_mk_iCycles_toCycles (i - 1) i (by simp) (hex i (by lia)))
      (hKP _ le_rfl) (ih (fun j hj ↦ hKP j (by lia)) (fun j hj ↦ hex j (by lia)))

end CategoryTheory.ObjectProperty
