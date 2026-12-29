/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

/-! # Sheaves vanishing at a point form a Serre class -/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (x : X)

/-- Modules with zero stalk at the specified point. -/
def stalkVanishing : ObjectProperty X.Modules := (stalkFunctor x).kernel

theorem stalkVanishing_iff (M : X.Modules) :
    stalkVanishing X x M ↔ x ∉ M.stalkSupport := by
  change IsZero ((stalkFunctor x).obj M) ↔ _
  rw [AddCommGrpCat.isZero_iff_subsingleton, mem_stalkSupport, not_nontrivial_iff_subsingleton]
  rfl

instance : (stalkVanishing X x).IsSerreClass := by
  unfold stalkVanishing Functor.kernel
  infer_instance

end AlgebraicGeometry.Scheme.Modules
