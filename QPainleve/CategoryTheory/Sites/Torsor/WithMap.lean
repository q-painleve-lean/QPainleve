/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic

/-!
# Morphisms of trivial torsors with maps to a representable target

For a group object acting on a subcanonical site, the points and arrows of
the action groupoid can be computed on the site itself. We combine
`trivialHomTrivialEquiv` for sections of sheaves with the lifted Yoneda
equivalences for the group and its action.
-/

public section

open Opposite

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap

open GrothendieckTopology
open scoped MonObj

/-- For an action of a group object `G` on `X`, a morphism between the trivial
torsors with orbit maps at `x` and `y` is a point of `G` carrying `x` to `y`.
Both points and transporters are morphisms in the original site, even when
the sheaves of points take values in a larger universe. -/
noncomputable def trivialHomTrivialEquivOfRepresentable
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (J : GrothendieckTopology C) [J.Subcanonical] (G : Grp C) (X : C) [ModObj G.X X]
    {U : C} (x y : U ⟶ X) :
    let Y := J.uliftYonedaMulActionSheaf.{w} G X
    let e := uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op U)
    (trivial Y (U := U) (e.symm x) ⟶ trivial Y (U := U) (e.symm y)) ≃
      { g : U ⟶ G.X // g • x = y } := by
  intro Y e
  refine (trivialHomTrivialEquiv Y (U := U) (e.symm x) (e.symm y)).trans ?_
  refine Equiv.subtypeEquiv (uliftYonedaGrpObjEquiv.{w} (J := J) G (op U)).toEquiv fun g ↦ ?_
  rw [← e.injective.eq_iff, uliftYonedaMulActionSheafSectionEquiv_smul G X g (e.symm x),
    e.apply_symm_apply x, e.apply_symm_apply y]
  rfl

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (J : GrothendieckTopology C) [J.Subcanonical] (G : Grp C) (X : C) [ModObj G.X X]
    {U : C}

/-- The identity on a trivial torsor corresponds to the identity of the acting group. -/
@[simp] theorem trivialHomTrivialEquivOfRepresentable_id (x : U ⟶ X) :
    (no_index (trivialHomTrivialEquivOfRepresentable.{w} J G X x x (𝟙 _))).val = 1 := by
  let Y := J.uliftYonedaMulActionSheaf.{w} G X
  let e := uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op U)
  change uliftYonedaGrpObjEquiv.{w} (J := J) G (op U)
    (trivialHomTrivialEquiv Y (U := U) (e.symm x) (e.symm x) (𝟙 _)).val = 1
  rw [← trivialHom_one (e.symm x), trivialHomTrivialEquiv_trivialHom, map_one]

/-- For a left action the transporter of a composite is the transporter of
the second morphism multiplied on the right by that of the first. -/
@[simp] theorem trivialHomTrivialEquivOfRepresentable_comp {x y z : U ⟶ X} :
    let Y := J.uliftYonedaMulActionSheaf.{w} G X
    let e := uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op U)
    let t := fun a : U ⟶ X ↦ trivial Y (U := U) (e.symm a)
    ∀ (f : t x ⟶ t y) (g : t y ⟶ t z),
      (no_index (trivialHomTrivialEquivOfRepresentable.{w} J G X x z (f ≫ g))).val =
        (trivialHomTrivialEquivOfRepresentable.{w} J G X y z g).val *
        (trivialHomTrivialEquivOfRepresentable.{w} J G X x y f).val := by
  intro Y e t f g
  let eG := uliftYonedaGrpObjEquiv.{w} (J := J) G (op U)
  let secEquiv := fun x y : U ⟶ X ↦
    trivialHomTrivialEquiv Y (U := U) (e.symm x) (e.symm y)
  change eG (secEquiv x z (f ≫ g)).val = eG (secEquiv y z g).val * eG (secEquiv x y f).val
  rw [← map_mul]
  apply congrArg eG
  obtain ⟨⟨b, hb⟩, rfl⟩ := (secEquiv x y).symm.surjective f
  obtain ⟨⟨c, hc⟩, rfl⟩ := (secEquiv y z).symm.surjective g
  simp only [secEquiv, trivialHomTrivialEquiv_symm_apply, trivialHom_comp,
    trivialHomTrivialEquiv_trivialHom]

end CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap
