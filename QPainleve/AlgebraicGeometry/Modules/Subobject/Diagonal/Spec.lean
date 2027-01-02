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
import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.AffineCokernel
import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Quasicoherent
import QPainleve.Algebra.Category.ModuleCat.Functor.Diagonal.Basic

/-! # The sheaf and linear diagonal rank tests on affine schemes -/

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

variable {I : Type*} (P : I → Subobject M)

/-- Over a spectrum with at most one point the sheaf diagonal is epic
exactly when arbitrary tuples of residue classes lift simultaneously. -/
theorem epi_quotientDiagonal_iff_surjective [Subsingleton (Spec R)] [Small.{u} I]
    [HasProduct fun i ↦ cokernel (P i).arrow] :
    Epi (Subobject.quotientDiagonal P) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (S (P i)).mkQ) := by
  have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := R)
  have : PreservesLimitsOfShape (Discrete I) (CategoryTheory.forget (ModuleCat.{u} R)) :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence (equivShrink.{u} I).symm) _
  rw [← (Γ₀).epi_map_iff_epi]
  exact (Γ₀).epi_map_quotientDiagonal_iff_surjective P

/-- For quasi-coherent inclusions on any affine base, the finite sheaf
diagonal is epic precisely when global sections map onto every tuple of
residue classes. -/
theorem epi_quotientDiagonal_iff_surjective_of_isQuasicoherent [Finite I] [M.IsQuasicoherent]
    (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent) :
    Epi (Subobject.quotientDiagonal P) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (S (P i)).mkQ) := by
  have := isQuasicoherent_quotientProduct P hP
  have hc : ∀ i, PreservesColimit (parallelPair (P i).arrow 0) Γ₀ :=
    fun i ↦ preservesCokernel_moduleSpecΓFunctor (P i).arrow
  have he : Epi (Subobject.quotientDiagonal P) ↔ Epi ((Γ₀).map (Subobject.quotientDiagonal P)) :=
    ⟨fun _ ↦ (ModuleCat.epi_iff_surjective _).mpr
      (moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent _),
     fun _ ↦ epi_of_epi_moduleSpecΓFunctor_map _⟩
  exact he.trans ((Γ₀).epi_map_quotientDiagonal_iff_surjective P)

/-- For quasi-coherent inclusions on any affine base, the finite
diagonal test can be performed entirely on global sections. -/
theorem hasDiagonalRank_iff_moduleSpecΓ [Finite I] [M.IsQuasicoherent]
    (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent) (r : ℕ) :
    HasDiagonalRank P r ↔ Submodule.HasDiagonalRank (fun i ↦ S (P i)) r := by
  have := isQuasicoherent_iInf_subobject P hP
  rw [hasDiagonalRank_iff, epi_quotientDiagonal_iff_surjective_of_isQuasicoherent P hP,
    isVectorBundleOfRank_iff_of_moduleSpecΓEquiv ((Γ₀).iInfLinearEquivOfMkMap P
      (Functor.mk_map_iInf_arrow.{u, u} _ P)), Submodule.hasDiagonalRank_iff]

end Scheme.Modules

end AlgebraicGeometry
