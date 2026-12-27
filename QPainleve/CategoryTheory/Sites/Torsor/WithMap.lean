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

open CategoryTheory Opposite

universe w v u

-- Spell out the target T ⟶ X so simp indexes the rule without an unop (op T) projection.
/-- Restricting the section represented by a site morphism is precomposition. -/
@[simp]
theorem CategoryTheory.GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv_symm_map
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    {J : GrothendieckTopology C} [J.Subcanonical] (G : Grp C) (X : C) [ModObj G.X X]
    {U V : C} (a : V ⟶ U) (x : U ⟶ X) :
    let Y := J.uliftYonedaMulActionSheaf.{w} G X
    let e (T : C) : Y.sheaf.obj.obj (op T) ≃ (T ⟶ X) :=
      GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op T)
    Y.sheaf.obj.map a.op ((e U).symm x) = (e V).symm (a ≫ x) := by
  intro Y e
  simpa only [GrothendieckTopology.uliftYonedaMulActionSheafRepresentableBy_homEquiv] using
    ((GrothendieckTopology.uliftYonedaMulActionSheafRepresentableBy.{w}
      (J := J) G X).homEquiv_comp a x).symm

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
    let e : Y.sheaf.obj.obj (op U) ≃ (U ⟶ X) :=
      uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op U)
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

/-- For left actions, the image of the source origin in the target torsor
is the inverse of the transporter carrying `x` to `y`. -/
theorem trivialHomTrivialEquivOfRepresentable_apply_one {x y : U ⟶ X} :
    let Y := J.uliftYonedaMulActionSheaf.{w} G X
    let e := uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op U)
    let eG := uliftYonedaGrpObjEquiv.{w} (J := J) G (op U)
    let t := fun a : U ⟶ X ↦ trivial Y (U := U) (e.symm a)
    ∀ f : t x ⟶ t y,
      eG (f.left.hom.hom.app (op (Over.mk (𝟙 U)))
        (1 : (J.uliftYonedaGrp.{w}.obj G).obj.obj (op U))) =
        (trivialHomTrivialEquivOfRepresentable.{w} J G X x y f).val⁻¹ := by
  intro Y e eG t f
  change _ = (eG (trivialHomTrivialEquiv Y (U := U) (e.symm x) (e.symm y) f).val)⁻¹
  rw [trivialHomTrivialEquiv_apply_coe, map_inv, inv_inv]

/-- Under the canonical trivializations, pulling back an arrow restricts its
transporter by precomposition. -/
@[simp] theorem trivialHomTrivialEquivOfRepresentable_pullback
    {V : C} (a : V ⟶ U) {x y : U ⟶ X} :
    let Y := J.uliftYonedaMulActionSheaf.{w} G X
    let e (T : C) : Y.sheaf.obj.obj (op T) ≃ (T ⟶ X) :=
      uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op T)
    let hx := uliftYonedaMulActionSheafSectionEquiv_symm_map.{w} (J := J) G X a x
    let hy := uliftYonedaMulActionSheafSectionEquiv_symm_map.{w} (J := J) G X a y
    ∀ φ : trivial Y (U := U) ((e U).symm x) ⟶ trivial Y (U := U) ((e U).symm y),
    (trivialHomTrivialEquivOfRepresentable.{w} J G X (a ≫ x) (a ≫ y)
      ((trivialOverMapPullbackIso a _ _ hx).hom ≫ (overMapPullback a).map φ ≫
        (trivialOverMapPullbackIso a _ _ hy).inv)).val =
      a ≫ (trivialHomTrivialEquivOfRepresentable.{w} J G X x y φ).val := by
  intro Y e hx hy φ
  let sec (T : C) (x y : T ⟶ X) :=
    trivialHomTrivialEquiv Y (U := T) ((e T).symm x) ((e T).symm y)
  let eG (T : C) := uliftYonedaGrpObjEquiv.{w} (J := J) G (op T)
  change eG V (sec V (a ≫ x) (a ≫ y) _).val = a ≫ eG U (sec U x y φ).val
  refine (congrArg (eG V) ?_).trans
    (uliftYonedaGrpObjEquiv_map.{w} (J := J) G a.op (sec U x y φ).val)
  obtain ⟨⟨g, hg⟩, rfl⟩ := (sec U x y).symm.surjective φ
  simp only [sec, trivialHomTrivialEquiv_symm_apply, trivialHomTrivialEquiv_trivialHom]
  rw [← Category.assoc, ← trivialHom_comp_trivialOverMapPullbackIso_hom a hx hy g hg,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, trivialHomTrivialEquiv_trivialHom]

/-- The arrow defined by a transporter acts on any local torsor section
by right multiplication by the restriction of its inverse. -/
@[simp] theorem trivialHomTrivialEquivOfRepresentable_symm_apply_left_hom_hom_app
    {x y : U ⟶ X} (g : {g : U ⟶ G.X // g • x = y}) (T : (Over U)ᵒᵖ)
    (b : (J.uliftYonedaGrp.{w}.obj G).obj.obj (op T.unop.left)) :
    ((trivialHomTrivialEquivOfRepresentable.{w} J G X x y).symm g).left.hom.hom.app T b =
      b * (J.uliftYonedaGrp.{w}.obj G).obj.map T.unop.hom.op
        ((uliftYonedaGrpObjEquiv.{w} (J := J) G (op U)).symm g.val)⁻¹ := by
  let Y := J.uliftYonedaMulActionSheaf.{w} G X
  let e := uliftYonedaMulActionSheafSectionEquiv.{w} (J := J) G X (op U)
  change ((trivialHomTrivialEquiv Y (U := U) (e.symm x) (e.symm y)).symm _).left.hom.hom.app T b = _
  rw [trivialHomTrivialEquiv_symm_apply, trivialHom_left_hom_hom_app]
  rfl

end CategoryTheory.Sheaf.MulActionSheaf.TorsorWithMap
