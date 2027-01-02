/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Point
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import QPainleve.AlgebraicGeometry.Modules.Subobject.Affine
import QPainleve.RingTheory.Spectrum.Prime.Rank

/-! # Dimensions on field-valued points -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

universe u

namespace AlgebraicGeometry.Scheme.Modules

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
  have := isQuasicoherent_of_subsingleton_spec (R := .of K) (U : (Spec (.of K)).Modules)
  have := isQuasicoherent_of_subsingleton_spec (R := .of K) (V : (Spec (.of K)).Modules)
  rw [isVectorBundleOfRank_interval_iff_moduleSpecΓ]
  exact Module.finite_projective_rankAtStalk_iff_finrank _

end AlgebraicGeometry.Scheme.Modules
