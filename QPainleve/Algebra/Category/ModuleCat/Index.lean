/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.LinearMap.Index
import TauCeti.Algebra.Module.LinearMap.Index

/-! # The linear index of isomorphic module arrows -/

public section

open CategoryTheory LinearMap

universe u

namespace ModuleCat

variable {R : Type*} [Ring R] {M N P Q : ModuleCat.{u} R}
    {f : M ⟶ N} {g : P ⟶ Q}

/-- An isomorphism of module arrows preserves the linear index. -/
theorem index_eq_of_arrow_iso (e : Arrow.mk f ≅ Arrow.mk g) : f.hom.index = g.hom.index := by
  have h : (Arrow.rightFunc.mapIso e).toLinearEquiv.toLinearMap ∘ₗ f.hom =
      g.hom ∘ₗ (Arrow.leftFunc.mapIso e).toLinearEquiv.toLinearMap :=
    congrArg ModuleCat.Hom.hom (Arrow.w e.hom).symm
  simpa only [index_equiv_comp, index_comp_equiv] using congrArg LinearMap.index h

end ModuleCat

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Ring R] {F G : C ⥤ ModuleCat.{u} R}

/-- The index of a natural transformation of module-valued functors
is constant on isomorphism classes. -/
theorem index_app_eq_of_iso (τ : F ⟶ G) {X Y : C} (α : X ≅ Y) :
    (τ.app X).hom.index = (τ.app Y).hom.index :=
  ModuleCat.index_eq_of_arrow_iso
    (Arrow.isoMk (F.mapIso α) (G.mapIso α) (τ.naturality α.hom))

end CategoryTheory.NatTrans
