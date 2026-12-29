/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Rank
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
public import QPainleve.AlgebraicGeometry.Modules.Point
import QPainleve.Algebra.Category.ModuleCat.Functor.Intersection
import QPainleve.AlgebraicGeometry.VectorBundle.Affine
import QPainleve.Algebra.Category.ModuleCat.Functor.Diagonal.Basic

/-! # The sheaf and linear diagonal rank tests on a one-point spectrum -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

namespace Scheme.Modules

variable {R : CommRingCat.{u}} {M : (Spec R).Modules}

local notation "Γ₀" => moduleSpecΓFunctor (R := R)
local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map Γ₀ (Subobject.arrow U)))

variable [Subsingleton (Spec R)] {I : Type*} (P : I → Subobject M)

/-- Over a spectrum with at most one point the sheaf diagonal is epic
exactly when arbitrary tuples of residue classes lift simultaneously. -/
theorem epi_quotientDiagonal_iff_surjective [Small.{u} I]
    [HasProduct fun i ↦ cokernel (P i).arrow] :
    Epi (Subobject.quotientDiagonal P) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (S (P i)).mkQ) := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := R)
  have : PreservesLimitsOfShape (Discrete I) (CategoryTheory.forget (ModuleCat.{u} R)) :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence (equivShrink.{u} I).symm) _
  rw [← (Γ₀).epi_map_iff_epi]
  exact (Γ₀).epi_map_quotientDiagonal_iff_surjective P

/-- Comparison with the finite projective rank condition, including
nonreduced spectra supported at one point. -/
theorem hasDiagonalRank_iff_moduleSpecΓ [Finite I] (r : ℕ) :
    HasDiagonalRank P r ↔ Submodule.HasDiagonalRank (fun i ↦ S (P i)) r := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := R)
  have := isQuasicoherent_of_subsingleton_spec (R := R)
    ((⨅ i, P i : Subobject M) : (Spec R).Modules)
  rw [hasDiagonalRank_iff, epi_quotientDiagonal_iff_surjective,
    isVectorBundleOfRank_iff_of_moduleSpecΓEquiv ((Γ₀).iInfLinearEquiv P),
    Submodule.hasDiagonalRank_iff]

end Scheme.Modules

end AlgebraicGeometry
