/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme

/-! # The ideal inclusion on stalks outside a closed subscheme -/

public section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

open Modules in
/-- The ideal inclusion is an isomorphism on stalks precisely off the closed subscheme. -/
@[simp] theorem isIso_linearStalkFunctor_map_sheafι_iff (I : X.IdealSheafData) (x : X) :
    IsIso ((linearStalkFunctor x).map I.sheafι) ↔ x ∉ I.support := by
  refine Iff.trans (I.shortExact_toPushforwardSubscheme.map (linearStalkFunctor x)).isIso_f_iff ?_
  change Limits.IsZero ((linearStalkFunctor x).obj I.pushforwardSubscheme) ↔ _
  rw [ModuleCat.isZero_iff_subsingleton, ← not_nontrivial_iff_subsingleton]
  exact not_congr I.nontrivial_stalk_pushforwardSubscheme_iff

end AlgebraicGeometry.Scheme.IdealSheafData
