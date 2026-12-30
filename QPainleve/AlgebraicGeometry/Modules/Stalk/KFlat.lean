/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import QPainleve.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-! # K-flatness of linear stalks on a scheme -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

instance isKFlat_linearStalkFunctor_mapHomologicalComplex_obj
    {X : Scheme.{u}} (x : X) (K : CochainComplex X.Modules ℤ) [K.IsKFlat] :
    CochainComplex.IsKFlat (((linearStalkFunctor x).mapHomologicalComplex (.up ℤ)).obj K) :=
  @SheafOfModules.isKFlat_stalkFunctor_mapHomologicalComplex_obj _ X.sheaf x _
    (inferInstanceAs K.IsKFlat)

end AlgebraicGeometry.Scheme.Modules
