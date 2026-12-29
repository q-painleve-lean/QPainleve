/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Reindexing fibrewise cores on a slice -/

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor

variable {C D : Type*} [Category* C] [Category* D] (S : C) (q : C ⥤ D)
    (H : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{v, u})

theorem core_over_mapId (i : LocallyDiscrete (Over S)ᵒᵖ) :
    ((Over.forget S ⋙ q).op.toPseudofunctor.comp H).core.mapId i =
      ((q.op.toPseudofunctor.comp H).core.over S).mapId i := by
  ext M
  apply Core.hom_ext
  erw [comp_mapId_eq_mapId' (Over.forget S).op.toPseudofunctor, mapId'_eq_mapId,
    core_mapId_hom_app_iso_hom]

theorem core_over_mapComp {i j k : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j) (b : j ⟶ k) :
    ((Over.forget S ⋙ q).op.toPseudofunctor.comp H).core.mapComp a b =
      ((q.op.toPseudofunctor.comp H).core.over S).mapComp a b := by
  ext M
  apply Core.hom_ext
  erw [comp_mapComp_eq_mapComp' (Over.forget S).op.toPseudofunctor, mapComp'_eq_mapComp,
    core_mapComp_hom_app_iso_hom]

variable {A : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, u}}
    (η : A ⟶ ((Over.forget S ⋙ q).op.toPseudofunctor.comp H).core)

/-- Regard a transformation into a reindexed core as one into the
restriction of the core, keeping the component functors unchanged. -/
-- The statement of `toCoreOver_naturality` needs the two component functors to reduce
-- to `η.app` before the equality of naturality isomorphisms is even well-typed.
@[expose] def StrongTrans.toCoreOver : A ⟶ ((q.op.toPseudofunctor.comp H).core.over S) where
  app i := η.app i
  naturality a := η.naturality a
  naturality_naturality α := η.naturality_naturality α
  naturality_id i := by
    erw [← core_over_mapId S q H i]
    exact η.naturality_id i
  naturality_comp a b := by
    erw [← core_over_mapComp S q H a b]
    exact η.naturality_comp a b

@[simp] theorem StrongTrans.toCoreOver_app (i : LocallyDiscrete (Over S)ᵒᵖ) :
    (StrongTrans.toCoreOver S q H η).app i = η.app i := by rfl

@[simp] theorem StrongTrans.toCoreOver_naturality {i j : LocallyDiscrete (Over S)ᵒᵖ}
    (a : i ⟶ j) :
    (StrongTrans.toCoreOver S q H η).naturality a = η.naturality a := by rfl

end CategoryTheory.Pseudofunctor
