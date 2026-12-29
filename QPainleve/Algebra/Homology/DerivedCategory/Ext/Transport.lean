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

/-- Additive transport of extensions agrees with linear transport for any
linear structure on the category. -/
theorem extAddEquivOfIso_smul {R : Type*} [Ring R] [Linear R C]
    (e : X ≅ X') (f : Y ≅ Y') (n : ℕ) (r : R) (a : Ext.{w} X Y n) :
    extAddEquivOfIso e f n (r • a) = r • extAddEquivOfIso e f n a := by
  simpa only [extLinearEquivOfIso_apply, extAddEquivOfIso_apply] using
    (extLinearEquivOfIso R e f n).map_smul r a

end TauCeti
