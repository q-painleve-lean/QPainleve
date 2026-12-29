/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Automorphism
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-! # Automorphisms of a graph line trivial after base change -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {f : X ⟶ S}

variable {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)
    {M : X.Modules} (h : f.graphLineProperty (Core.mk M))

include H in
/-- Pullback kills precisely those automorphisms given by units
congruent to one modulo the kernel on global functions. -/
theorem ker_mapAut_pullback_of_graphLineProperty :
    ((pullback p).mapAut M).ker =
      (RingHom.ker g.appTop.hom).principalUnitGroup.map
        (graphLineAutMulEquiv h).toMonoidHom := by
  rw [Ideal.principalUnitGroup_ker]
  ext a
  obtain ⟨r, rfl⟩ := (graphLineAutMulEquiv h).surjective a
  rw [MonoidHom.mem_ker, ← graphLineAutMulEquiv_pullback h H,
    map_eq_one_iff _ (graphLineAutMulEquiv _).injective]
  rw [← MonoidHom.mem_ker]
  exact (Subgroup.mem_map_iff_mem (x := r) (K := (Units.map g.appTop.hom.toMonoidHom).ker)
    (f := (graphLineAutMulEquiv h).toMonoidHom)
    (graphLineAutMulEquiv h).injective).symm

include H h in
/-- Lifting automorphisms through a change of base is equivalent to
lifting units on the base itself. -/
theorem surjective_mapAut_pullback_iff_of_graphLineProperty :
    Function.Surjective ((pullback p).mapAut M) ↔
      Function.Surjective (Units.map g.appTop.hom.toMonoidHom) := by
  let e := graphLineAutMulEquiv (M := (pullback p).obj M) (H.graphLineProperty_pullback h)
  have he : ((pullback p).mapAut M) ∘ graphLineAutMulEquiv h =
      e ∘ Units.map g.appTop.hom.toMonoidHom :=
    funext fun r ↦ (graphLineAutMulEquiv_pullback h H r).symm
  rw [← Function.Surjective.of_comp_iff _ (graphLineAutMulEquiv h).surjective,
    he, Function.Surjective.of_comp_iff' e.bijective]

include H h in
/-- Every automorphism lifts across a thickening of an affine base. -/
theorem surjective_mapAut_pullback_of_graphLineProperty_of_isThickening
    [IsAffine S] [IsThickening g] :
    Function.Surjective ((pullback p).mapAut M) :=
  (H.surjective_mapAut_pullback_iff_of_graphLineProperty h).mpr
    g.units_map_appTop_surjective_of_isThickening

end CategoryTheory.IsPullback
