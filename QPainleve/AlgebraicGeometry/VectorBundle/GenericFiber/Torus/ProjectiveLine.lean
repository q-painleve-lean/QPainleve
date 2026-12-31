/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion.Image
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TorusChart
public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.Torus.Shift

/-! # The shift on the generic fiber in the first Laurent coordinate -/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus.Operators

attribute [local instance] Scheme.Modules.sectionsBaseModule

universe u

variable {K : Type u} [CommRing K] [IsDomain K]
    (E : FiniteLocallyFreeSheaf (projectiveLine K)) {q : Kˣ}

local notation "j" => torusChart K 0

/-- In the zero chart, the shift on the torus sections extends to a
semilinear bijection over the pullback by the geometric `qShift`. -/
theorem existsUnique_qShift_genericFiber
    (p : Operators q (Module.End K Γ(E.obj, j ''ᵁ ⊤)))
    (hx : ∀ x, (j).chartRingEquiv (T 1) • x = p.X.val x) :
    ∃! G : ((genericFiber (projectiveLine K)).obj E).obj →ₛₗ[(qShift K q).hom.functionFieldMap.hom]
        ((genericFiber (projectiveLine K)).obj E).obj,
      Function.Bijective G ∧ Function.Semiconj (E.sectionsToGenericFiber (j ''ᵁ ⊤)) p.F.val G :=
  p.existsUnique_genericFiber_shift E j (torusChart_over K 0) hx
    ((j).functionFieldMap_chartToFunctionField j _ (torusChart_zero_comp_qShift K q))

end QPainleve.IntegralTorus.Operators
