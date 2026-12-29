/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Triangle identities in the bicategory of categories -/

public section

open CategoryTheory Bicategory

universe v' u'

namespace CategoryTheory.Cat

/-- A pointwise left triangle identity gives the bicategorical triangle in `Cat`. -/
theorem leftZigzagIso_isoMk_eq {X Y : Cat.{v', u'}} {P : X ⟶ Y} {Q : Y ⟶ X}
    (e : 𝟭 _ ≅ P.toFunctor ⋙ Q.toFunctor) (d : Q.toFunctor ⋙ P.toFunctor ≅ 𝟭 _)
    (h : ∀ x, P.toFunctor.map (e.hom.app x) ≫ d.hom.app (P.toFunctor.obj x) = 𝟙 _) :
    leftZigzagIso (f := P) (g := Q) (Cat.Hom.isoMk e) (Cat.Hom.isoMk d) = λ_ P ≪≫ (ρ_ P).symm := by
  apply Iso.ext
  ext x
  simpa [leftZigzagIso, leftZigzag, bicategoricalComp] using h x

end CategoryTheory.Cat

namespace CategoryTheory.Bicategory.Equivalence

open Cat

variable {X Y X' Y' : Cat.{v', u'}} (e : Bicategory.Equivalence X Y)
    (d : Bicategory.Equivalence X' Y') {g : X ⟶ X'} {h : Y ⟶ Y'}
    (α : g ≫ d.hom ≅ e.hom ≫ h) (p : Y)

/-- Evaluate the mate using the unit at the target and the counit at the source. -/
theorem mateIsoEquiv_hom_app :
    (e.mateIsoEquiv d α).hom.toNatTrans.app p =
      d.unit.hom.toNatTrans.app (g.toFunctor.obj (e.inv.toFunctor.obj p)) ≫
        d.inv.toFunctor.map (α.hom.toNatTrans.app (e.inv.toFunctor.obj p)) ≫
          d.inv.toFunctor.map (h.toFunctor.map (e.counit.hom.toNatTrans.app p)) := by
  simp [mateEquiv_apply, Bicategory.Adjunction.homEquiv₁_apply,
    Bicategory.Adjunction.homEquiv₂_apply]

/-- Evaluate the inverse mate using the inverse counit and inverse unit. -/
theorem mateIsoEquiv_inv_app :
    (e.mateIsoEquiv d α).inv.toNatTrans.app p =
      d.inv.toFunctor.map (h.toFunctor.map (e.counit.inv.toNatTrans.app p)) ≫
        d.inv.toFunctor.map (α.inv.toNatTrans.app (e.inv.toFunctor.obj p)) ≫
          d.unit.inv.toNatTrans.app (g.toFunctor.obj (e.inv.toFunctor.obj p)) := by
  simp only [Bicategory.Equivalence.mateIsoEquiv_apply_inv, mateEquiv_symm_apply,
    Bicategory.Adjunction.homEquiv₁_symm_apply, leftUnitor_inv, Bicategory.Equivalence.adj_unit,
    Bicategory.Equivalence.symm_unit, Iso.symm_hom, associator_hom, Category.id_comp,
    associator_inv, Category.comp_id, Bicategory.Adjunction.homEquiv₂_symm_apply,
    comp_whiskerRight, whisker_assoc, Bicategory.Equivalence.adj_counit,
    Bicategory.Equivalence.symm_counit, comp_whiskerLeft, rightUnitor_hom, Category.assoc,
    Hom.toNatTrans_comp, whiskerRight_toNatTrans, Hom.id_toFunctor, Functor.whiskerRight_twice,
    whiskerLeft_toNatTrans, Functor.whiskerLeft_twice, NatTrans.comp_app, Functor.id_obj,
    Functor.associator_hom_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Hom.comp_toFunctor, Functor.comp_obj]
  erw [Category.id_comp]
  rfl

end CategoryTheory.Bicategory.Equivalence
