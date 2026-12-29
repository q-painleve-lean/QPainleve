/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic

/-! # Transport of Yoneda products along isomorphisms -/

public section

open CategoryTheory CategoryTheory.Abelian

universe u v w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z X' Y' Z' : C}

/-- Simultaneous change of source and target by isomorphisms respects composition. -/
theorem extAddEquivOfIso_comp (e : X ≅ X') (f : Y ≅ Y') (g : Z ≅ Z')
    {i j n : ℕ} (a : Ext.{w} X Y i) (b : Ext.{w} Y Z j) (h : i + j = n) :
    extAddEquivOfIso e g n (a.comp b h) =
      (extAddEquivOfIso e f i a).comp (extAddEquivOfIso f g j b) h := by
  simp only [extAddEquivOfIso_apply]
  rw [Ext.comp_assoc_of_first_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_assoc_of_third_deg_zero]

end TauCeti

namespace CategoryTheory.Abelian.Ext

open DerivedCategory

universe w'

/-- Under the inverse of the derived Hom equivalence, shifted composition is
the Yoneda product. -/
theorem homEquiv_symm_comp {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    [HasDerivedCategory.{w'} C] {X Y Z : C} {i j n : ℕ}
    (a : ShiftedHom ((singleFunctor C 0).obj X) ((singleFunctor C 0).obj Y) (i : ℤ))
    (b : ShiftedHom ((singleFunctor C 0).obj Y) ((singleFunctor C 0).obj Z) (j : ℤ))
    (h : i + j = n) :
    (homEquiv.{w', w} (n := n)).symm (a.comp b (by lia)) =
      (homEquiv.symm a).comp (homEquiv.symm b) h := by
  rw [Equiv.symm_apply_eq]
  change _ = ((homEquiv.{w', w}.symm a).comp (homEquiv.symm b) h).hom
  rw [comp_hom]
  simp only [hom, Equiv.apply_symm_apply]

end CategoryTheory.Abelian.Ext
