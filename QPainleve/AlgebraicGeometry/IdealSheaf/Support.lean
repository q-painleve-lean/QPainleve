/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme

/-! # Stalk support of the structure sheaf of a closed subscheme and its twists -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The support of the direct image of the structure sheaf is the closed subset
cut out by the ideal sheaf. -/
@[simp] theorem stalkSupport_pushforwardSubscheme (I : X.IdealSheafData) :
    I.pushforwardSubscheme.stalkSupport = I.support :=
  Set.ext fun _ ↦ mem_stalkSupport.trans I.nontrivial_stalk_pushforwardSubscheme_iff

/-- Tensoring with the structure sheaf of a closed subscheme gives a
module supported on that subscheme, without any flatness condition. -/
theorem stalkSupport_tensor_pushforwardSubscheme_subset (I : X.IdealSheafData)
    (M : X.Modules) : (M ⊗ I.pushforwardSubscheme).stalkSupport ⊆ I.support := by
  rw [← I.stalkSupport_pushforwardSubscheme]
  intro p hp
  by_contra h
  have : Subsingleton (TopCat.Presheaf.stalk I.pushforwardSubscheme.val.presheaf p : Ab) :=
    not_nontrivial_iff_subsingleton.mp (mt mem_stalkSupport.mpr h)
  exact not_nontrivial_iff_subsingleton.mpr
    (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M
      I.pushforwardSubscheme p).injective.subsingleton (mem_stalkSupport.mp hp)

end AlgebraicGeometry.Scheme.IdealSheafData
