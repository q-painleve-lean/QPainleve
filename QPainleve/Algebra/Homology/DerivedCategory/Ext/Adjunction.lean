/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.Algebra.Homology.Ext.Basic
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Exact adjunctions and Ext with fixed source

For an exact adjunction, the map on Ext induced by the right adjoint corresponds to
precomposition with the counit. This is dual to the unit criterion in
`TauCeti.Algebra.Homology.Ext.Map.Adjunction`.
-/

public section

open CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Adjunction

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits F]

/-- The right adjoint induces a bijection on Ext exactly when precomposition with
the counit at the source induces a bijection. -/
theorem mapExt_bijective_iff_precomp_counit_app (adj : F ⊣ G) (X Y : D) (n : ℕ) :
    Function.Bijective (G.mapExtAddHom.{w', w} X Y n) ↔
      Function.Bijective ((Ext.mk₀ (adj.counit.app X)).precomp Y (zero_add n)) := by
  have := adj.left_adjoint_additive
  have : F.IsLeftAdjoint := adj.isLeftAdjoint
  have : PreservesFiniteColimits F := inferInstance
  have he : adj.extEquiv ∘
      (Ext.mk₀ (adj.counit.app X)).precomp Y (zero_add n) = G.mapExtAddHom X Y n := by
    funext a
    simp [Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [← he]
  exact adj.extEquiv.bijective.of_comp_iff' _

/-- If the counit is invertible at the source, the right adjoint induces a bijection
on Ext in every degree and for every target. -/
theorem mapExt_bijective_of_isIso_counit_app (adj : F ⊣ G) (X Y : D) (n : ℕ)
    [IsIso (adj.counit.app X)] : Function.Bijective (G.mapExtAddHom.{w', w} X Y n) := by
  apply (adj.mapExt_bijective_iff_precomp_counit_app X Y n).mpr
  let e := TauCeti.extAddEquivOfIso (asIso (adj.counit.app X)).symm (Iso.refl Y) n
  have he : ⇑e = ⇑((Ext.mk₀ (adj.counit.app X)).precomp Y (zero_add n)) := by
    funext α
    simp [e]
  exact he ▸ e.bijective

end CategoryTheory.Adjunction
