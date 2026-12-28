/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Pullback on Picard kernels

A commutative square carries a line bundle trivial on one side to a line bundle
trivial on the opposite side.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.CommSq

variable {P Y Z X : Scheme.{u}} {j : P ⟶ Y} {g : P ⟶ Z} {f : Y ⟶ X} {i : Z ⟶ X}
  (h : CommSq j g f i)

/-- Pullback along a commutative square, restricted to the kernels of Picard pullback. -/
def picardKernelPullback :
    (LineBundleClass.pullbackHom i).ker →* (LineBundleClass.pullbackHom j).ker :=
  ((LineBundleClass.pullbackHom f).comp (Subgroup.subtype _)).codRestrict _ fun a ↦ by
    have ha := MonoidHom.mem_ker.mp a.property
    rw [LineBundleClass.pullbackHom_apply] at ha
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply,
      LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_comp, h.w, ← LineBundleClass.pullback_comp, ha,
      LineBundleClass.pullback_one]

/-- The underlying class is the ordinary pullback. -/
@[simp] theorem coe_picardKernelPullback (a : (LineBundleClass.pullbackHom i).ker) :
    (h.picardKernelPullback a).val = LineBundleClass.pullback f a.val := by
  simp only [picardKernelPullback, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, LineBundleClass.pullbackHom_apply]

end CategoryTheory.CommSq
