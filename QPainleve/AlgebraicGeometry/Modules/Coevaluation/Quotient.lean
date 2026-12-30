/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Coevaluation.Boundary
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Quotient

/-! # The boundary test for decomposition triangles on arbitrary affine models -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {T : Triangle (DerivedCategory X.Modules)}

open TauCeti TauCeti.DerivedDeRham

/-- For a candidate decomposition the boundary condition can be tested
using all perfect models and the actual quotient rings. In particular
the test does not depend on a choice of affine cover or of models. -/
theorem boundaryTriangles_iff_forall_isIso_quotient
    {A : ObjectProperty (DerivedCategory X.Modules)}
    (I : X.IdealSheafData) (hT : T ∈ distTriang _) (hB : isPerfect X T.obj₁)
    (h₁ : A.leftOrthogonal T.obj₁) (h₃ : A T.obj₃) (hY : isPerfect X T.obj₃) :
    boundaryTriangles (I.support : Set X) A T ↔
      ∀ (W : X.Opens) (hW : IsAffineOpen W),
        letI := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
        letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
        letI := HasDerivedCategory.standard (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))
        ∀ {M N : DerivedCategory (ModuleCat.{u} Γ(X, W))} {a : M ⟶ N},
          IsPerfect Γ(X, W) M → IsPerfect Γ(X, W) N →
          (Arrow.mk ((tilde.functor Γ(X, W)).mapDerivedCategory.map a) ≅
            Arrow.mk (hW.fromSpec.derivedRestrict.map T.mor₃)) →
          IsIso ((derivedExtendScalars (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))).map a) := by
  rw [boundaryTriangles_iff, and_iff_right hT, and_iff_right hB,
    and_iff_right h₁, and_iff_right h₃]
  exact support_subset_derivedIsoLocus_iff_forall_isIso_quotient I T.mor₃ hY
    ((isPerfect X).le_shift (1 : ℤ) _ hB)

end AlgebraicGeometry.Scheme.Modules
