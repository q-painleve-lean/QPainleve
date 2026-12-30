/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic

/-! # Cokernels of determinant maps -/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

/-- On bundles of the same rank the determinant map and the map on top
exterior powers have the same cokernel, without a monomorphism hypothesis. -/
theorem cokernel_determinant_eq {X : Scheme.{u}} {r : ℕ} {E F : FixedRank X r} (φ : E ⟶ F) :
    cokernel ((determinant X r).map φ).hom =
      cokernel ((exteriorPower X r).map φ.hom).hom := by
  have hcongr {A A' B B' : X.Modules} (h₁ : A' = A) (h₂ : B = B') (f : A ⟶ B) :
      cokernel (eqToHom h₁ ≫ f ≫ eqToHom h₂) = cokernel f := by
    subst h₁ h₂
    simp
  rw [determinant_map_hom, exteriorPower_map_hom]
  exact (hcongr _ _ _).trans (hcongr _ _ _).symm

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
