/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.CategoryTheory.Subobject.Equivalence

/-! # The subobject order isomorphism of an invertible homogeneous action -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Mod (weightAction)
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Subobject hiding pullback
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {L M : Y.Modules}

namespace Filtration.Action

variable {A : Y.Modules} [MonObj A] (W : Mod Y.Modules A) (j : L ⟶ A)

variable [IsIso (weightAction W j)]

/-- First tensor the inclusion, then use the action isomorphism. -/
theorem actionImage_eq_mapIso (U : Subobject W.X) [Mono ((tensorLeft L).map U.arrow)] :
    actionImage W j U = mapIsoToOrderIso (asIso (weightAction W j))
      (Subobject.mk ((tensorLeft L).map U.arrow)) := by
  rw [actionImage_def, mapIsoToOrderIso_apply, map_mk, tensorHom_def', Category.assoc]
  exact imageSubobject_mono ((tensorLeft L).map U.arrow ≫ weightAction W j)

variable [SheafOfModules.isInvertible Y L]

/-- The subobject action of an invertible weight gives an order
automorphism, without trivializing its line bundle. -/
def actionOrderIso : Subobject W.X ≃o Subobject W.X :=
  ((tensorLeft L).asEquivalence.subobjectOrderIso W.X).trans
    (mapIsoToOrderIso (asIso (weightAction W j)))

@[simp] theorem actionOrderIso_apply (U : Subobject W.X) :
    actionOrderIso W j U = actionImage W j U := by
  rw [actionOrderIso, OrderIso.trans_apply, actionImage_eq_mapIso]
  have h := (tensorLeft L).asEquivalence.subobjectOrderIso_mk W.X U.arrow
  rw [mk_arrow] at h
  exact congrArg (mapIsoToOrderIso (asIso (weightAction W j))) h

end Filtration.Action

end AlgebraicGeometry.Scheme.Modules
