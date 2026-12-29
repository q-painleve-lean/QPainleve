/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.Stalk
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Single.Source

/-! # Computing derived morphisms by taking stalks -/

public section

open CategoryTheory DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
  {x : X} [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))]
  [IsLocallyNoetherian X]

/-- The derived stalk computes maps from a finite-type quasi-coherent module
in degree `i` when every point of its support specializes to `x`. Only the
target cohomology in the common range needs to be quasi-coherent. -/
theorem mapDerivedCategory_map_bijective_linearStalkFunctor_of_specializes
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (h : ∀ q ∈ M.stalkSupport, q ⤳ x)
    {K : DerivedCategory X.Modules} (a i : ℤ) [K.IsGE a]
    (hK : ∀ j ∈ Set.Icc a i, ((homologyFunctor _ j).obj K).IsQuasicoherent) :
    Function.Bijective ((linearStalkFunctor x).mapDerivedCategory.map :
      ((singleFunctor _ i).obj M ⟶ K) → _) := by
  apply (linearStalkFunctor x).mapDerivedCategory_map_bijective_singleFunctor_of_isGE.{u, u}
    _ a i
  intro j hj n
  have := hK j hj
  exact mapExt_linearStalkFunctor_bijective_of_specializes x M _ h n

end AlgebraicGeometry.Scheme.Modules
