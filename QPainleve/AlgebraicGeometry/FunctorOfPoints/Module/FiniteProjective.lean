/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.FiniteProjective
public import TauCeti.RingTheory.PicardGroup.RankOne

/-! # The rank-zero and rank-one fibres of finite projective modules -/

public section

open CategoryTheory

universe u v

namespace TauCeti.CommAlgCat

/-- The fibre over the base algebra inherits closure under isomorphisms
when regarded as a property on the ordinary module category. -/
instance finiteProjectiveOfRank_closedUnderIsomorphisms_base (R : Type u) [CommRing R] (r : ℕ) :
    ObjectProperty.IsClosedUnderIsomorphisms (C := ModuleCat.{u} R)
      ((finiteProjectiveOfRank R r).prop ⟨Opposite.op (Opposite.op (CommAlgCat.of R R))⟩) :=
  inferInstanceAs ((finiteProjectiveOfRank R r).prop
    ⟨Opposite.op (Opposite.op (CommAlgCat.of R R))⟩).IsClosedUnderIsomorphisms

variable {R : Type u} [CommRing R] {S : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ}
    {M : ModuleCat.{v} S.as.unop.unop}

/-- The rank-one fibre consists of invertible modules. -/
theorem finiteProjectiveOfRank_one_iff :
    (finiteProjectiveOfRank R 1).prop S M ↔ Module.Invertible S.as.unop.unop M := by
  rw [finiteProjectiveOfRank_prop_iff, and_assoc, Module.invertible_iff_rankAtStalk_eq_one]

/-- Rank zero singles out the zero modules. -/
theorem finiteProjectiveOfRank_zero_iff :
    (finiteProjectiveOfRank R 0).prop S M ↔ CategoryTheory.Limits.IsZero M := by
  rw [finiteProjectiveOfRank_prop_iff, and_assoc, ModuleCat.isZero_iff_subsingleton]
  constructor
  · rintro ⟨_, _, h⟩
    exact (Module.rankAtStalk_eq_zero_iff_subsingleton (R := S.as.unop.unop)).mp (funext h)
  · intro h
    exact ⟨inferInstance, inferInstance, fun p ↦
      congrFun ((Module.rankAtStalk_eq_zero_iff_subsingleton (R := S.as.unop.unop)).mpr h) p⟩

end TauCeti.CommAlgCat
