/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Complex
public import QPainleve.AlgebraicGeometry.Modules.Flat.Double
public import TauCeti.AlgebraicGeometry.Modules.Derived.Pullback

/-! # Derived pullback of a finite diagonal complex -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject HomologicalComplex DerivedCategory
open CategoryTheory.Limits hiding pullback

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} [Finite I] (U : I → Subobject M)

local notation "diag" V:arg => double (quotientDiagonal V) ComplexShape.up_rel_zero_one

/-- Flatness of the ambient sheaf and of each quotient makes the diagonal K-flat. -/
theorem isKFlat_double_quotientDiagonal (hm : M.IsFlatOver (𝟙 Y))
    (hq : ∀ i, IsFlatOver (cokernel (U i).arrow) (𝟙 Y)) :
    CochainComplex.IsKFlat (diag U) :=
  isKFlat_double_of_isFlatOver _ _ hm ((flatOver _).prop_product hq)

variable [HasDerivedCategory.{v} Y.Modules] [HasDerivedCategory.{w} T.Modules]
    [CochainComplex.IsKFlat (diag U)] (g : T ⟶ Y)

/-- Derived pullback of a K-flat diagonal is the diagonal of the pullback images. -/
def derivedPullbackDiagonalIso :
    g.derivedPullback.obj (Q.obj (diag U)) ≅ Q.obj (diag (fun i ↦ pulled g (U i))) :=
  g.derivedPullbackKFlatIso (diag U) ≪≫ Q.mapIso (pulledDiagonalComplexIso U g)

/-- The comparison computes derived pullback and then identifies the two terms. -/
theorem derivedPullbackDiagonalIso_def :
    derivedPullbackDiagonalIso U g =
      g.derivedPullbackKFlatIso (diag U) ≪≫ Q.mapIso (pulledDiagonalComplexIso U g) :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules
