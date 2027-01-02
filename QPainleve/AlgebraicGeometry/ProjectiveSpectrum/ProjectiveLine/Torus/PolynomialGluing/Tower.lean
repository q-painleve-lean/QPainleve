/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Comparison
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PullbackTower

/-! # Unit and composition laws for comparisons of glued bundles -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

namespace PolynomialLattices

variable {M : Type u} [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M]
    [IsScalarTower R R[T;T⁻¹] M] (L : PolynomialLattices R M)

local notation "E" => ObjectProperty.FullSubcategory.obj (bundle L)

/-- Over the identity on the coefficient ring the canonical pullback comparison is
characterized by acting trivially on the original Laurent module. -/
theorem pullbackIso_hom_eq_pullbackId_iff {f : M →ₗ[R] M} (hf : IsBaseChange R f)
    (ht : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (T 1 : R[T;T⁻¹]) • f x)
    (hc : ∀ i, (Submodule.span R (f '' (L.chart i : Set M)) : Set M) = L.chart i) :
    (L.pullbackIso R hf ht L hc).hom =
      (pullbackCongr (baseChangeProjection_self R)).hom.app E ≫
        (pullbackId (projectiveLine R)).hom.app E ↔ ∀ x, f x = x := by
  constructor
  · intro h x
    have e := L.pullbackIso_hom_app_pullbackLaurent R hf ht L hc x
    rw [h, pullbackLaurent_apply, pullbackId_hom_app_baseChangeTorusSections] at e
    exact L.gluedLaurentEquiv.symm.injective e.symm
  · intro h
    apply L.pullbackLaurent_hom_ext R
      (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R
        L.bundle.property)
    intro x
    rw [pullbackIso_hom_app_pullbackLaurent, pullbackLaurent_apply,
      pullbackId_hom_app_baseChangeTorusSections, h]

variable (A : Type u) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "w" => baseChangeProjection_comp_baseChangeProjection R S A

variable {N : Type u} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module S[T;T⁻¹] N] [IsScalarTower S S[T;T⁻¹] N]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (ht : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • f x)

variable (K : PolynomialLattices S N)

variable (hc : ∀ i, (Submodule.span S (f '' (L.chart i : Set M)) : Set N) = K.chart i)

variable {P : Type u} [AddCommGroup P] [Module R P] [Module S P] [Module A P]
    [IsScalarTower R A P] [IsScalarTower S A P] [Module A[T;T⁻¹] P]
    [IsScalarTower A A[T;T⁻¹] P]
    {g : N →ₗ[S] P} (hg : IsBaseChange A g)
    (hu : ∀ x, g ((T 1 : S[T;T⁻¹]) • x) = (T 1 : A[T;T⁻¹]) • g x)
    (J : PolynomialLattices A P)
    (hd : ∀ i, (Submodule.span A (g '' (K.chart i : Set N)) : Set P) = J.chart i)
    {h : M →ₗ[R] P} (hh : IsBaseChange A h)
    (hv : ∀ x, h ((T 1 : R[T;T⁻¹]) • x) = (T 1 : A[T;T⁻¹]) • h x)
    (he : ∀ i, (Submodule.span A (h '' (L.chart i : Set M)) : Set P) = J.chart i)

/-- The bundle comparisons for arbitrary realizations of the three coefficient extensions form
a commuting triangle exactly when the original module maps do. -/
theorem pullback_map_pullbackIso_hom_comp_eq_iff :
    (pullback (baseChangeProjection S A)).map (L.pullbackIso S hf ht K hc).hom ≫
      (K.pullbackIso A hg hu J hd).hom =
      (pullbackCompIsoOfEq w).hom.app E ≫ (L.pullbackIso A hh hv J he).hom ↔
      ∀ x, g (f x) = h x := by
  rw [pullback_map_comp_eq_iff_forall_baseChangeTorusSections S A
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree A
      J.bundle.property)]
  rw [L.gluedLaurentEquiv.symm.surjective.forall]
  simp only [← pullbackLaurent_apply, pullbackIso_hom_app_pullbackLaurent,
    EmbeddingLike.apply_eq_iff_eq]

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine
