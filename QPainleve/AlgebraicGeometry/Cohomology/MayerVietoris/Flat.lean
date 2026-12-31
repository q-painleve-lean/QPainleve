/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic

/-! # Flat sections over a two-open cover -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsFlatOver

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} [M.IsQuasicoherent]

/-- Base-flatness gives flat sections over each affine open. -/
theorem flat_sectionsBase_of_isAffineOpen (hM : M.IsFlatOver (X ↘ Spec (.of R)))
    {W : X.Opens} (hW : IsAffineOpen W) :
    Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (Opposite.op W)) :=
  flat_sections_of_flat_stalk R M hW fun x ↦ (isFlatOver_over_iff R M).mp hM x

/-- On a cover by two affine opens with affine intersection, vanishing of
first cohomology makes the global sections of a base-flat sheaf flat. -/
theorem flat_cohomology_zero_of_two_affine_opens (hM : M.IsFlatOver (X ↘ Spec (.of R)))
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hI : IsAffineOpen (U ⊓ V)) (hc : U ⊔ V = ⊤) [Subsingleton (Cohomology M 1)] :
    Module.Flat R (Cohomology M 0) := by
  have := hM.flat_sectionsBase_of_isAffineOpen hU
  have := hM.flat_sectionsBase_of_isAffineOpen hV
  have := hM.flat_sectionsBase_of_isAffineOpen hI
  exact flat_cohomology_zero_of_subsingleton_cohomology_one M U V hc

end AlgebraicGeometry.Scheme.Modules.IsFlatOver
