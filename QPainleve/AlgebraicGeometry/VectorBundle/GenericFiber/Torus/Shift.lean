/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.Basic
public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.AffineChart
import QPainleve.Algebra.Module.LocalizedModule.Semilinear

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
  have hs : (K[T;T⁻¹]⁰).map (rescaleEquiv q).toRingEquiv.toRingHom = K[T;T⁻¹]⁰ :=
    MulEquivClass.map_nonZeroDivisors (rescaleEquiv q)
  have he := IsLocalizedModule.existsUnique_bijective_semilinear_of_map_eq
    X.functionField X.functionField (E.chartSectionsToGenericFiber j)
    (E.chartSectionsToGenericFiber j) (p.laurentShift hx') hs (p.laurentShift_bijective hx')
    (τ := τ) (fun a ↦ by
      change τ (j.chartToFunctionField a) = j.chartToFunctionField (rescaleEquiv q a)
      rw [hτ, rescaleEquiv_apply])
  simpa only [Function.Semiconj, laurentShift_apply, chartSectionsToGenericFiber_apply] using he

end QPainleve.IntegralTorus.Operators
