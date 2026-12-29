/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-! # Support of a line bundle restricted to a closed subscheme -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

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
