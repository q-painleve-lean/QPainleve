/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Regular.SMul

/-! # Regularity of a scalar action through an embedding -/

public section

/-- An injective operator intertwining the scalar action through an
embedding detects regularity on the source. -/
theorem Function.Injective.isSMulRegular_of_comp_smul {L M S : Type*} [SMul S L]
    {i : L → M} {g : M → M} {t : S} (hi : Function.Injective i) (hg : Function.Injective g)
    (ht : ∀ x, i (t • x) = g (i x)) : IsSMulRegular L t :=
  fun x y e ↦ hi (hg ((ht x).symm.trans ((congrArg i e).trans (ht y))))
