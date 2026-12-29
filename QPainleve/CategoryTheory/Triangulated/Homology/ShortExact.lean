/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence

/-! # Short exact homology sequences from vanishing -/

public section

namespace CategoryTheory

open Limits Pretriangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]

/-- Vanishing of the adjacent groups at the outer vertices of a distinguished triangle
makes its degree-`k` homology sequence short exact. -/
theorem Functor.homologySequence_shortExact_of_isZero {A : Type*} [Category* A] [Abelian A]
    (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
    (T : Triangle D) (hT : T ∈ distTriang D) (k : ℤ)
    (h₃ : IsZero ((H.shift (k - 1)).obj T.obj₃))
    (h₁ : IsZero ((H.shift (k + 1)).obj T.obj₁)) :
    (ShortComplex.mk _ _ (H.homologySequence_comp T hT k)).ShortExact :=
  (H.homologySequence_shortExact_iff T hT (k - 1) k (k + 1) (by lia) rfl).mpr
    ⟨h₃.eq_of_src _ _, h₁.eq_of_tgt _ _⟩

end CategoryTheory
