/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk

/-! # Support of a line bundle restricted to a closed subscheme -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- Tensoring with the structure sheaf of a closed subscheme gives a
module supported on that subscheme, without any flatness condition. -/
theorem stalkSupport_tensor_pushforwardSubscheme_subset (I : X.IdealSheafData)
    (M : X.Modules) : (M ⊗ I.pushforwardSubscheme).stalkSupport ⊆ I.support := by
  intro p hp
  by_contra h
  have : Subsingleton (TopCat.Presheaf.stalk I.pushforwardSubscheme.val.presheaf p : Ab) :=
    not_nontrivial_iff_subsingleton.mp (mt I.nontrivial_stalk_pushforwardSubscheme_iff.mp h)
  exact not_nontrivial_iff_subsingleton.mpr
    (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M
      I.pushforwardSubscheme p).injective.subsingleton (mem_stalkSupport.mp hp)

/-- The restriction of a line bundle to a closed subscheme, pushed back
to the ambient scheme, has support exactly the underlying closed set. -/
@[simp] theorem stalkSupport_tensor_pushforwardSubscheme (I : X.IdealSheafData)
    (M : InvertibleSheaf X) :
    (M.obj ⊗ I.pushforwardSubscheme).stalkSupport = I.support := by
  refine (stalkSupport_eq_range I.subschemeι (IsClosedImmersion.isClosedEmbedding _)
    ((InvertibleSheaf.pullback I.subschemeι).obj M) ?_).trans I.range_subschemeι
  simpa only [FiniteLocallyFreeSheaf.pullback_obj_obj, ObjectProperty.ιOfLE_obj_obj,
    InvertibleSheaf.pullback_obj_obj] using
    I.tensorPushforwardSubschemeIso ((InvertibleSheaf.toFiniteLocallyFree X).obj M)

end AlgebraicGeometry.Scheme.IdealSheafData
