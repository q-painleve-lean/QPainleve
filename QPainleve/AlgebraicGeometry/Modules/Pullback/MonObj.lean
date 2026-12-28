/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.CategoryTheory.Monoidal.Grp.OfMap

/-! # Monoid objects under successive pullbacks -/

public section

open CategoryTheory MonoidalCategory MonObj
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules

/-- The pullback comparison on a sheaf of algebras respects the
unit and product from the two successive pullbacks. -/
theorem isMonHom_pullbackComp {Y T S : Scheme.{u}} (x : S ⟶ T) (f : T ⟶ Y)
    (A : Y.Modules) [MonObj A] :
    IsMonHom (M := (pullback x).obj ((pullback f).obj A)) ((pullbackComp x f).hom.app A) :=
  NatTrans.isMonHom_app (F := pullback f ⋙ pullback x) (G := pullback (x ≫ f)) (X := A)
    (hF := Functor.monObjObj (F := pullback x) ((pullback f).obj A))
    (one := η[A]) (mul := μ[A]) (pullbackComp x f).hom (by simp) (by simp) (by simp) (by simp)

end AlgebraicGeometry.Scheme.Modules
