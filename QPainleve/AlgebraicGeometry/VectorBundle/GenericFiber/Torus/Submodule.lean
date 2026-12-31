/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion.Image
public import QPainleve.Algebra.QuantumTorus.Rational
public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.AffineChart
public import QPainleve.AlgebraicGeometry.Scheme.AffineChart.Sections

/-! # Torus submodules and invariant subspaces in a generic fiber -/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open scoped nonZeroDivisors

namespace QPainleve.IntegralTorus.Operators

attribute [local instance] Scheme.Modules.sectionsBaseModule

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of K))]
    (E : FiniteLocallyFreeSheaf X) (j : Spec (.of K[T;T⁻¹]) ⟶ X)
    [IsOpenImmersion j]
    (hj : j ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K K[T;T⁻¹])))
    {q : Kˣ} (p : Operators q (Module.End K Γ(E.obj, j ''ᵁ ⊤)))
    (hx : ∀ x, j.chartRingEquiv (T 1) • x = p.X.val x)
    (hq : ¬ IsOfFinOrder q) {τ : X.functionField →+* X.functionField}
    {G : ((genericFiber X).obj E).obj →ₛₗ[τ] ((genericFiber X).obj E).obj}
    (he : Function.Semiconj (E.sectionsToGenericFiber (j ''ᵁ ⊤)) p.F.val G)

/-- The order correspondence of §2.6. Only the forward shift is needed
on the generic side. No basis of torus sections or generic trivialization
is used. -/
def genericFiberOrderIso :
    {S : Submodule K Γ(E.obj, j ''ᵁ ⊤) // ∀ a, Set.MapsTo (p.lift a) S S} ≃o
      {L : Submodule X.functionField ((genericFiber X).obj E).obj // Set.MapsTo G L L} := by
  let := Module.compHom Γ(E.obj, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
  let := j.chartToFunctionField.toAlgebra
  let := Module.compHom ((genericFiber X).obj E).obj j.chartToFunctionField
  have := j.isFractionRing_chartToFunctionField
  have := IsScalarTower.of_compHom K[T;T⁻¹] X.functionField ((genericFiber X).obj E).obj
  have := j.isScalarTower_sections_chartRingEquiv hj E.obj
  have := E.isLocalizedModule_chartSectionsToGenericFiber j
  have hx' : Algebra.lsmul K K Γ(E.obj, j ''ᵁ ⊤) (T 1 : K[T;T⁻¹]) = p.X.val :=
    LinearMap.ext hx
  have := j.finite_sections_chartRingEquiv E.obj
  have he' : Function.Semiconj (E.chartSectionsToGenericFiber j) p.F.val G := by
    rw [coe_chartSectionsToGenericFiber]
    exact he
  exact p.rationalOrderIso hx' hq he'

variable (S : {S : Submodule K Γ(E.obj, j ''ᵁ ⊤) // ∀ a, Set.MapsTo (p.lift a) S S})
    (L : {L : Submodule X.functionField ((genericFiber X).obj E).obj // Set.MapsTo G L L})

@[simp]
theorem genericFiberOrderIso_apply :
    (p.genericFiberOrderIso E j hj hx hq he S).val =
      Submodule.span X.functionField (E.sectionsToGenericFiber (j ''ᵁ ⊤) '' S.val) := by
  unfold genericFiberOrderIso
  erw [rationalOrderIso_apply, coe_chartSectionsToGenericFiber]

@[simp↓]
theorem genericFiberOrderIso_eq_bot_iff :
    (p.genericFiberOrderIso E j hj hx hq he S).val = ⊥ ↔ S.val = ⊥ := by
  unfold genericFiberOrderIso
  erw [rationalOrderIso_eq_bot_iff]

@[simp↓]
theorem genericFiberOrderIso_eq_top_iff :
    (p.genericFiberOrderIso E j hj hx hq he S).val = ⊤ ↔ S.val = ⊤ := by
  unfold genericFiberOrderIso
  erw [rationalOrderIso_eq_top_iff]

@[simp↓]
theorem genericFiberOrderIso_ne_bot_iff :
    (p.genericFiberOrderIso E j hj hx hq he S).val ≠ ⊥ ↔ S.val ≠ ⊥ :=
  not_congr (p.genericFiberOrderIso_eq_bot_iff E j hj hx hq he S)

@[simp↓]
theorem genericFiberOrderIso_ne_top_iff :
    (p.genericFiberOrderIso E j hj hx hq he S).val ≠ ⊤ ↔ S.val ≠ ⊤ :=
  not_congr (p.genericFiberOrderIso_eq_top_iff E j hj hx hq he S)

@[simp]
theorem mem_genericFiberOrderIso_symm_apply (x : Γ(E.obj, j ''ᵁ ⊤)) :
    x ∈ ((p.genericFiberOrderIso E j hj hx hq he).symm L).val ↔
      E.sectionsToGenericFiber (j ''ᵁ ⊤) x ∈ L.val := by
  unfold genericFiberOrderIso
  erw [rationalOrderIso_symm_apply]
  exact (congrArg (· ∈ L.val) (E.chartSectionsToGenericFiber_apply j x)).to_iff

/-- A torus submodule contains every section with generic value in its rational span. -/
@[simp↓]
theorem sectionsToGenericFiber_mem_genericFiberOrderIso_iff (x : Γ(E.obj, j ''ᵁ ⊤)) :
    E.sectionsToGenericFiber (j ''ᵁ ⊤) x ∈ (p.genericFiberOrderIso E j hj hx hq he S).val ↔
      x ∈ S.val := by
  rw [← p.mem_genericFiberOrderIso_symm_apply E j hj hx hq he, OrderIso.symm_apply_apply]

/-- The nonzero proper submodules are exactly the tests of intermediate generic rank. -/
theorem genericFiberOrderIso_finrank_iff :
    (0 < Module.finrank X.functionField (p.genericFiberOrderIso E j hj hx hq he S).val ∧
      Module.finrank X.functionField (p.genericFiberOrderIso E j hj hx hq he S).val <
        Module.finrank X.functionField ((genericFiber X).obj E).obj) ↔
      S.val ≠ ⊥ ∧ S.val ≠ ⊤ := by
  unfold genericFiberOrderIso
  erw [rationalOrderIso_finrank_iff]

/-- Preservation of torus submodules by a bundle map can be checked at the
generic point. The map need not intertwine the shifts. -/
theorem mapsTo_genericFiberOrderIso_iff
    {F : FiniteLocallyFreeSheaf X} (f : E ⟶ F)
    {r : Kˣ} (p' : Operators r (Module.End K Γ(F.obj, j ''ᵁ ⊤)))
    (hx' : ∀ x, j.chartRingEquiv (T 1) • x = p'.X.val x) (hr : ¬ IsOfFinOrder r)
    {σ : X.functionField →+* X.functionField}
    {H : ((genericFiber X).obj F).obj →ₛₗ[σ] ((genericFiber X).obj F).obj}
    (he' : Function.Semiconj (F.sectionsToGenericFiber (j ''ᵁ ⊤)) p'.F.val H)
    (S' : {S : Submodule K Γ(F.obj, j ''ᵁ ⊤) // ∀ a, Set.MapsTo (p'.lift a) S S}) :
    Set.MapsTo ((genericFiber X).map f).hom
      (p.genericFiberOrderIso E j hj hx hq he S).val
      (p'.genericFiberOrderIso F j hj hx' hr he' S').val ↔
      Set.MapsTo (f.hom.app (j ''ᵁ ⊤)) S.val S'.val := by
  constructor
  · intro h x hS
    rw [SetLike.mem_coe, ← p'.sectionsToGenericFiber_mem_genericFiberOrderIso_iff
      F j hj hx' hr he', sectionsToGenericFiber_naturality]
    exact h ((p.sectionsToGenericFiber_mem_genericFiberOrderIso_iff E j hj hx hq he S x).mpr hS)
  · intro h
    rw [genericFiberOrderIso_apply, genericFiberOrderIso_apply]
    apply Submodule.mapsTo_span (f := ((genericFiber X).map f).hom.hom)
    rintro _ ⟨x, hS, rfl⟩
    exact ⟨_, h hS, sectionsToGenericFiber_naturality f _ x⟩

end QPainleve.IntegralTorus.Operators
