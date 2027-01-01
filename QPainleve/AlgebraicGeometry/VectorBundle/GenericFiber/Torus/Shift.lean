/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.RationalShift
public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.AffineChart

/-! # Extending a torus shift to the generic fiber -/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open scoped nonZeroDivisors

namespace QPainleve.IntegralTorus.Operators

attribute [local instance] Scheme.Modules.sectionsBaseModule

universe u

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of K))]
    (E : FiniteLocallyFreeSheaf X) (j : Spec (.of K[T;T⁻¹]) ⟶ X)
    [IsOpenImmersion j] [Nonempty (j ''ᵁ ⊤)]
    (hj : j ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K K[T;T⁻¹])))
    {q : Kˣ} (p : Operators q (Module.End K Γ(E.obj, j ''ᵁ ⊤)))
    (hx : ∀ x, j.chartRingEquiv (T 1) • x = p.X.val x)

include hj hx in
/-- The shift on the sections of a torus chart extends uniquely to a
bijective semilinear map over every compatible endomorphism of the
function field. This holds even for a root of unity. -/
theorem existsUnique_genericFiber_shift {τ : X.functionField →+* X.functionField}
    (hτ : ∀ a, τ (j.chartToFunctionField a) = j.chartToFunctionField (rescale K q a)) :
    ∃! G : ((genericFiber X).obj E).obj →ₛₗ[τ] ((genericFiber X).obj E).obj,
      Function.Bijective G ∧ Function.Semiconj (E.sectionsToGenericFiber (j ''ᵁ ⊤)) p.F.val G := by
  let := Module.compHom Γ(E.obj, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
  let := j.chartToFunctionField.toAlgebra
  let := Module.compHom ((genericFiber X).obj E).obj j.chartToFunctionField
  have := j.isFractionRing_chartToFunctionField
  have := IsScalarTower.of_compHom K[T;T⁻¹] X.functionField ((genericFiber X).obj E).obj
  have := j.isScalarTower_sections_chartRingEquiv hj E.obj
  have := E.isLocalizedModule_chartSectionsToGenericFiber j
  have hx' : Algebra.lsmul K K Γ(E.obj, j ''ᵁ ⊤) (T 1 : K[T;T⁻¹]) = p.X.val :=
    LinearMap.ext hx
  have he := p.existsUnique_rationalShift hx' X.functionField (E.chartSectionsToGenericFiber j)
    (τ := τ) hτ
  simpa only [Function.Semiconj, chartSectionsToGenericFiber_apply] using he

end QPainleve.IntegralTorus.Operators
