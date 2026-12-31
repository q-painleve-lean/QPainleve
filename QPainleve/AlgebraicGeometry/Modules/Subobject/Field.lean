/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Point
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import QPainleve.AlgebraicGeometry.VectorBundle.Field
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import QPainleve.Algebra.Category.ModuleCat.Functor.Subobject

/-! # Dimensions on field-valued points -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On an affine scheme with at most one point, sections of an exhaustive
family of subobjects span the whole module. -/
theorem iSup_sections_eq_top {R : CommRingCat.{u}} [Subsingleton (Spec R)]
    {X : (Spec R).Modules} {ι : Type*} {P : ι → Subobject X} (h : ⨆ i, P i = ⊤) :
    ⨆ i, LinearMap.range (moduleSpecΓFunctor.map (P i).arrow).hom = ⊤ := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := R)
  simpa only [OrderIso.map_iSup, OrderIso.map_top,
    Equivalence.subobjectOrderIsoSubmodule_apply] using!
    congrArg ((moduleSpecΓFunctor (R := R)).asEquivalence.symm.subobjectOrderIsoSubmodule X) h

variable {K : Type u} [Field K] {M : (Spec (.of K)).Modules}

local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)
local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G (Subobject.arrow U)))

/-- An interval bundle at a field point gives the actual subquotient
of section spaces, of the prescribed dimension. -/
theorem isVectorBundleOfRank_interval_iff {U V : Subobject M} (h : U ≤ V) (r : ℕ) :
    isVectorBundleOfRank (Spec (.of K)) r (cokernel (ofLE _ _ h)) ↔
      Module.Finite K ((S V).Subquotient (S U)) ∧
        Module.finrank K ((S V).Subquotient (S U)) = r := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
  exact isVectorBundleOfRank_iff_finrank_of_equiv ((G).intervalLinearEquiv h) r

end AlgebraicGeometry.Scheme.Modules
