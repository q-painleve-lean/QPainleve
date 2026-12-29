/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Over

/-! # Canonical descent data for modules over a base scheme -/

public noncomputable section

open CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Limits hiding pullback
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {B : Scheme.{u}} {J : Type*} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y)

open Pseudofunctor.DescentData

theorem over_toDescentData_obj_hom (M : Y.left.Modules) {X : Over B} (r : X ⟶ Y)
    {i j : J} (p : X ⟶ T i) (q : X ⟶ T j) (hp : p ≫ f i = r) (hq : q ≫ f j = r) :
    (((modulesPseudofunctor.over B).toDescentData f).obj M).hom r p q hp hq =
      (pullbackCompIsoOfCommSq (show CommSq p.left q.left (f i).left (f j).left from
        ⟨congrArg Over.Hom.left (hp.trans hq.symm)⟩)).hom.app M := by
  exact modulesPseudofunctor_toDescentData_obj_hom (fun l ↦ (f l).left)
    (i := i) (j := j) (a := p.left) (b := q.left) r.left
    (congrArg Over.Hom.left hp) (congrArg Over.Hom.left hq) M

end AlgebraicGeometry.Scheme.Modules
