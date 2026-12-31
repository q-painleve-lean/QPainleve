/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Length
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import TauCeti.RingTheory.Length

/-! # Length over an algebra with algebraically closed ground field -/

public section

namespace Module

/-- For a module finite-dimensional over an algebraically closed field,
length over a commutative algebra equals dimension over the field.
Only the residue fields occurring in the module need be finite over
the ground field, so there is no finiteness hypothesis on the algebra. -/
theorem length_eq_finrank_of_isAlgClosed (K R M : Type*) [Field K] [IsAlgClosed K]
    [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M] [modK : Module K M]
    [IsScalarTower K R M] [Module.Finite K M] : length R M = ↑(finrank K M) := by
  have h : IsFiniteLength R M := TauCeti.isFiniteLength_of_tower K
    (length_ne_top_iff.mp length_ne_top)
  rw [← length_eq_finrank]
  revert modK
  induction h using IsFiniteLength.rec with
  | of_subsingleton =>
    intro _ _ _
    rw [length_eq_zero, length_eq_zero]
  | @of_simple_quotient M _ _ N hs _ ih =>
    intro _ _ _
    have : Module.Finite K N := Module.Finite.of_injective (N.subtype.restrictScalars K)
      N.injective_subtype
    rw [N.length_eq_length_add_length_quotient,
      (N.restrictScalars K).length_eq_length_add_length_quotient,
      ((Submodule.restrictScalarsEquiv K R M N).restrictScalars K).length_eq,
      (Submodule.Quotient.restrictScalarsEquiv K N).length_eq, ih,
      length_eq_one R (M ⧸ N),
      length_eq_finrank K (M ⧸ N),
      IsSimpleModule.finrank_eq_one_of_isMulCommutative R (M ⧸ N) K, Nat.cast_one]

end Module
