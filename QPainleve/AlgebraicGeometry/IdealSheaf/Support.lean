/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Tensor
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme

/-! # Stalk support of the structure sheaf of a closed subscheme and its twists -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The complement of the empty pole locus is nonempty on a nonempty scheme. -/
instance nonempty_compl_support_top [Nonempty X] :
    Nonempty (⊤ : X.IdealSheafData).support.compl := by
  rw [support_top]
  exact ⟨⟨Classical.arbitrary X, fun h ↦ h⟩⟩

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
  exact (M.stalkSupport_tensor_subset _).trans Set.inter_subset_right

end AlgebraicGeometry.Scheme.IdealSheafData
