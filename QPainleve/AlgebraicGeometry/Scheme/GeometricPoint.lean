/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ResidueField

/-! # Testing open subsets at geometric points -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {Y : Scheme.{u}}

/-- An open is the whole scheme if every geometric point lands in it. -/
theorem Opens.eq_top_iff_forall_geometric (V : Y.Opens) :
    V = ⊤ ↔ ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      Set.range x ⊆ V := by
  constructor
  · intro h K _ _ x
    simp [h]
  · intro h
    exact top_le_iff.mp fun y _ ↦ h (Y.fromSpecAlgebraicClosure y)
      ⟨default, Y.fromSpecAlgebraicClosure_apply y _⟩

end AlgebraicGeometry.Scheme
