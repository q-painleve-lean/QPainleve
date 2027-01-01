/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import QPainleve.AlgebraicGeometry.VectorBundle.Degree.Action
import TauCeti.AlgebraicGeometry.VectorBundle.RiemannRoch

/-! # Euler characteristics of twisted vector bundles on the projective line -/

public section

open CategoryTheory MonoidalCategory Module
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {k : Type u} [Field k] {n : ℕ}

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "P" => projectiveLine k
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d

/-- Riemann–Roch in coordinates, including the twist by minus one whose
Euler characteristic equals the original bundle degree. -/
theorem finrank_cohomology_tensor_sub (E : FiniteLocallyFreeSheaf.FixedRank P n) (t : ℤ) :
    (finrank k (Cohomology (E.obj.obj ⊗ 𝒪(t)) 0) : ℤ) -
      finrank k (Cohomology (E.obj.obj ⊗ 𝒪(t)) 1) =
      vectorBundleDegree k E + n * (t + 1) := by
  let L : InvertibleSheaf P := ObjectProperty.FullSubcategory.mk (𝒪(t)) inferInstance
  have h := eulerCharBelow_eq_vectorBundleDegree_add_mul_one_sub_genus k
    (infinitySection_over k) (E.twist L)
  rw [genus_eq_zero, vectorBundleDegree_twist k
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := P) k).le,
    twist_obj_obj, eulerCharBelow_two] at h
  rw [show InvertibleSheaf.eulerDegree k L = t from eulerDegree_twistingSheaf k t] at h
  convert h using 1
  ring

open MonoidalLeftAction FiniteLocallyFreeSheaf in
/-- Euler characteristic on the projective line computes the degree of
the twist by one, for bundles of any rank. -/
theorem eulerCharBelow_eq_degree_twist_one (F : FiniteLocallyFreeSheaf P) :
    let N : InvertibleSheaf P := ObjectProperty.FullSubcategory.mk (𝒪(1)) inferInstance
    eulerCharBelow k P F.obj 2 = degree k (N ⊙ₗ F) := by
  dsimp only
  rw [degree_actionObj k (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := P) k).le,
    degree_def, eulerDegree_twistingSheaf,
    eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k
      (bijective_baseRingToGlobalSections k).surjective, genus_eq_zero]
  simp

end TauCeti.AlgebraicGeometry.projectiveLine
