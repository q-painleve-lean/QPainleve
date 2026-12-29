/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FieldPoint
import QPainleve.RingTheory.Spectrum.Prime.Rank

/-! # Recognizing a complex of vector spaces from its dual -/

public section

open CategoryTheory

universe u w

namespace DerivedCategory

variable {k : Type u} [Field k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- Testing against the field placed in all degrees detects the single-degree
property, including finiteness of the surviving space. -/
theorem singleDegreeProperty_iff_hom_to_field (U : DerivedCategory (ModuleCat.{u} k))
    (i : ℤ) (r : ℕ) :
    singleDegreeProperty k i r U ↔
      (∀ j : ℤ, j ≠ i → Subsingleton (U ⟶ (singleFunctor _ j).obj (ModuleCat.of k k))) ∧
      Module.Finite k (U ⟶ (singleFunctor _ i).obj (ModuleCat.of k k)) ∧
      Module.finrank k (U ⟶ (singleFunctor _ i).obj (ModuleCat.of k k)) = r := by
  let e := (homToInjectiveSingleLinearEquiv k U (ModuleCat.of k k) i).trans
    (ModuleCat.homLinearEquiv (S := k))
  simp only [singleDegreeProperty_iff_homology, subsingleton_hom_singleFunctor_iff_isZero_homology]
  rw [TauCeti.CommAlgCat.finiteProjectiveOfRank_prop_iff, and_assoc (a := Module.Finite _ _),
    Module.finite_projective_rankAtStalk_iff_finrank, Module.Finite.equiv_iff e,
    e.finrank_eq, Module.finite_dual_iff, Subspace.dual_finrank_eq]

end DerivedCategory
