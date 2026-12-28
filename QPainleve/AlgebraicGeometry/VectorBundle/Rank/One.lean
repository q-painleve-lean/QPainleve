/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-! # The rank-one criterion for invertibility -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The rank-one condition, stated without a chosen bundle presentation. -/
theorem exists_fixedRank_one_iff_isInvertible (M : X.Modules) :
    (∃ E : FiniteLocallyFreeSheaf.FixedRank X 1, Nonempty (E.obj.obj ≅ M)) ↔
      isInvertible X M := by
  constructor
  · rintro ⟨E, ⟨e⟩⟩
    exact (isInvertible X).prop_of_iso e
      ((E.obj.isInvertible_iff_forall_rank_eq_one).mpr E.rank_apply)
  · intro h
    let L : InvertibleSheaf X := ⟨M, h⟩
    exact ⟨(InvertibleSheaf.fixedRankOneEquiv X).functor.obj L,
      ⟨eqToIso (InvertibleSheaf.fixedRankOneEquiv_functor_obj_obj X L)⟩⟩

end AlgebraicGeometry.Scheme.Modules
