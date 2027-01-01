/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.LaurentBaseChange
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Recovery
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.Algebra.Polynomial.Laurent.BaseChange
import QPainleve.RingTheory.Pure.Localization
import QPainleve.RingTheory.Pure.Polynomial
import QPainleve.RingTheory.Pure.ScalarAction
import TauCeti.LinearAlgebra.Span.ScalarTower

/-!
# Scalar extension of glued polynomial lattices

The pulled back bundle has the prescribed coefficient extension as its
Laurent module. The images of its charts are the spans over the new
base of the original polynomial lattices. Intertwining just the Laurent
variable suffices to identify the comparison in any coordinates.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "π" => baseChangeProjection R S
local notation "B(" M ")" => Functor.obj (pullback π) M

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

namespace PolynomialLattices

variable {M : Type u} [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M]
    [IsScalarTower R R[T;T⁻¹] M] (L : PolynomialLattices R M)

local notation "E(" A "," K ")" => ObjectProperty.FullSubcategory.obj
  (Functor.obj (Equivalence.inverse (torusLatticeEquivalence A)) (toTorusLattices K))
local notation "V" => B(E(R,L))

/-- The extension map from the original Laurent module to the torus sections
of the pulled back bundle. -/
def pullbackLaurent :
    letI := sectionsBaseModule S V U(S)
    letI := Module.compHom Γ(V, U(S)) (algebraMap R S)
    M →ₗ[R] Γ(V, U(S)) := by
  let := sectionsBaseModule R E(R,L) U(R)
  have := isScalarTower_laurentModule R E(R,L)
  exact (baseChangeTorusSections S E(R,L)).comp
    (L.gluedLaurentEquiv.symm.restrictScalars R).toLinearMap

theorem pullbackLaurent_apply (x : M) :
    L.pullbackLaurent S x =
      baseChangeTorusSections S E(R,L) (L.gluedLaurentEquiv.symm x) := by rfl

/-- Laurent multiplication commutes with coefficient extension. -/
theorem pullbackLaurent_smul (p : R[T;T⁻¹]) (x : M) :
    L.pullbackLaurent S (p • x) =
      AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) p • L.pullbackLaurent S x := by
  rw [pullbackLaurent_apply, _root_.map_smul, baseChangeTorusSections_smul,
    pullbackLaurent_apply]

/-- Compatibility with both positive and negative Laurent powers. -/
@[simp] theorem pullbackLaurent_T_smul (n : ℤ) (x : M) :
    L.pullbackLaurent S ((T n : R[T;T⁻¹]) • x) = (T n : S[T;T⁻¹]) • L.pullbackLaurent S x := by
  rw [pullbackLaurent_smul, mapRingHom_T]

/-- Pulling back a bundle morphism commutes with the maps from the
original Laurent modules. -/
theorem pullbackLaurent_naturality {M' : Type u} [AddCommGroup M'] [Module R M']
    [Module R[T;T⁻¹] M'] [IsScalarTower R R[T;T⁻¹] M'] (L' : PolynomialLattices R M')
    (φ : E(R,L) ⟶ E(R,L')) (x : M) :
    ((pullback π).map φ).app U(S) (L.pullbackLaurent S x) =
      L'.pullbackLaurent S (L'.gluedLaurentEquiv (φ.app U(R) (L.gluedLaurentEquiv.symm x))) := by
  rw [pullbackLaurent_apply, pullbackLaurent_apply, LinearEquiv.symm_apply_apply,
    baseChangeTorusSections_naturality]

/-- Pulling back the glued bundle extends the coefficients of its common module. -/
theorem isBaseChange_pullbackLaurent :
    letI := sectionsBaseModule S V U(S)
    letI := Module.compHom Γ(V, U(S)) (algebraMap R S)
    letI := IsScalarTower.of_compHom R S Γ(V, U(S))
    IsBaseChange S (L.pullbackLaurent S) := by
  let := sectionsBaseModule R E(R,L) U(R)
  let := sectionsBaseModule S V U(S)
  let := Module.compHom Γ(V, U(S)) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(V, U(S))
  have := isScalarTower_laurentModule R E(R,L)
  unfold pullbackLaurent
  exact IsBaseChange.comp_equiv (L.gluedLaurentEquiv.symm.restrictScalars R) _
    (isBaseChange_baseChangeTorusSections S E(R,L))

/-- Both chart images on the pullback are generated over the extended
coefficient ring by their original polynomial lattices. -/
theorem chartRange_pullback_eq_span_pullbackLaurent (i : Fin 2) :
    letI := sectionsBaseModule S V U(S)
    chartRange S V i = (Submodule.span S (L.pullbackLaurent S '' (L.chart i : Set M)) :
      Set Γ(V, U(S))) := by
  rw [chartRange_pullback_eq_span_baseChangeTorusSections,
    ← L.gluedLaurentEquiv_image_chartRange, Set.image_image]
  simp only [pullbackLaurent_apply, LinearEquiv.symm_apply_apply]

/-- Maps from the pullback agree if they agree on the original common
module. The target need only have injective restrictions to the torus. -/
theorem pullbackLaurent_hom_ext {Y : (projectiveLine S).Modules} [Y.IsQuasicoherent]
    (hy : ∀ i, Function.Injective (Y.presheaf.map (homOfLE (inf_basicOpen_coord_le S i)).op))
    {φ ψ : V ⟶ Y} (h : ∀ x, φ.app U(S) (L.pullbackLaurent S x) =
      ψ.app U(S) (L.pullbackLaurent S x)) : φ = ψ := by
  let := sectionsBaseModule S V U(S)
  let := Module.compHom Γ(V, U(S)) (algebraMap R S)
  let := sectionsBaseModule S Y U(S)
  have := IsScalarTower.of_compHom R S Γ(V, U(S))
  let a (g : V ⟶ Y) : Γ(V, U(S)) →ₗ[S] Γ(Y, U(S)) :=
    (((sectionsBasePresheafFunctor S).map g).app (Opposite.op U(S))).hom
  have he := (L.isBaseChange_pullbackLaurent S).algHom_ext (a φ) (a ψ) h
  have he' : φ.appₗ U(S) = ψ.appₗ U(S) := by
    ext x
    rw [Hom.appₗ_apply, Hom.appₗ_apply]
    exact LinearMap.congr_fun he x
  have hu := (existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange S hy (ψ.appₗ U(S))).mpr (by
    rintro i _ ⟨x, rfl⟩
    rw [Hom.appₗ_apply]
    exact ⟨ψ.app D(S,i) x, (ψ.naturality_apply (homOfLE (inf_basicOpen_coord_le S i)) x).symm⟩)
  exact hu.unique he' rfl

variable {N : Type u} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module S[T;T⁻¹] N] [IsScalarTower S S[T;T⁻¹] N]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (ht : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • f x)

/-- Compare with any realization of the coefficient extension carrying
the specified Laurent action. -/
def pullbackLaurentEquiv : Γ(V, U(S)) ≃ₗ[S[T;T⁻¹]] N := by
  let := sectionsBaseModule S V U(S)
  let := Module.compHom Γ(V, U(S)) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(V, U(S))
  have := isScalarTower_laurentModule S V
  exact (L.isBaseChange_pullbackLaurent S).laurentEquiv
    (u := fun x ↦ (T 1 : R[T;T⁻¹]) • x) (L.pullbackLaurent_T_smul S 1) ht hf

@[simp] theorem pullbackLaurentEquiv_apply (x : M) :
    L.pullbackLaurentEquiv S hf ht (L.pullbackLaurent S x) = f x := by
  simp only [pullbackLaurentEquiv, IsBaseChange.laurentEquiv_apply]

@[simp] theorem pullbackLaurentEquiv_symm_apply (x : M) :
    (L.pullbackLaurentEquiv S hf ht).symm (f x) = L.pullbackLaurent S x := by
  rw [LinearEquiv.symm_apply_eq, pullbackLaurentEquiv_apply]

/-- The comparison sends chart sections precisely onto the scalar
extension of the corresponding lattice. -/
theorem pullbackLaurentEquiv_image_chartRange (i : Fin 2) :
    L.pullbackLaurentEquiv S hf ht '' chartRange S V i =
      (Submodule.span S (f '' (L.chart i : Set M)) : Set N) := by
  let := sectionsBaseModule S V U(S)
  have := isScalarTower_laurentModule S V
  let F := (L.pullbackLaurentEquiv S hf ht).toLinearMap.restrictScalars S
  rw [chartRange_pullback_eq_span_pullbackLaurent]
  change (Submodule.map F _ : Set N) = _
  rw [Submodule.map_span, Set.image_image]
  simp only [F, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap,
    pullbackLaurentEquiv_apply]

/-- Extend a pair of polynomial lattices along any coefficient change.
The chart modules are finite projective even for nonflat base change. -/
def baseChange : PolynomialLattices S N :=
  ofBundle (isFiniteLocallyFree_pullback π
    ((torusLatticeEquivalence R).inverse.obj L.toTorusLattices).property)
    (L.pullbackLaurentEquiv S hf ht)

@[simp] theorem coe_baseChange_chart (i : Fin 2) :
    ((L.baseChange S hf ht).chart i : Set N) =
      (Submodule.span S (f '' (L.chart i : Set M)) : Set N) := by
  rw [baseChange, coe_ofBundle_chart, pullbackLaurentEquiv_image_chartRange]

/-- Each lattice embeds purely over the coefficient ring. In particular,
tensoring with a nonflat algebra still preserves both inclusions. -/
theorem isPure_chart_subtype (i : Fin 2) :
    letI := chartPolynomialModule R M i
    letI := isScalarTower_chartPolynomialModule R M i
    ((L.chart i).restrictScalars R).subtype.IsPure := by
  let := chartPolynomialModule R M i
  have := isScalarTower_chartPolynomialModule R M i
  have := L.projective i
  have := L.localized i
  change ((L.chart i).subtype.restrictScalars R).IsPure
  rw [IsLocalizedModule.isPure_away_iff Polynomial.X (L.chart i).subtype]
  exact ((Polynomial.isPure_lsmul_iff_contentIdeal_eq_top _).mpr
    Polynomial.contentIdeal_X).lsmul_of_flat

/-- The extension map preserves regularity on either chart. -/
theorem mapsTo_baseChange_chart (i : Fin 2) :
    Set.MapsTo f (L.chart i) ((L.baseChange S hf ht).chart i) := by
  rw [coe_baseChange_chart, Set.mapsTo_iff_image_subset]
  exact Submodule.subset_span

/-- On each chart the induced map itself exhibits extension of scalars.
In particular, no extra relations appear when taking the image span. -/
theorem isBaseChange_restrict_chart (i : Fin 2) :
    letI := chartPolynomialModule R M i
    letI := isScalarTower_chartPolynomialModule R M i
    letI := chartPolynomialModule S N i
    letI := isScalarTower_chartPolynomialModule S N i
    let Q := ((L.baseChange S hf ht).chart i).restrictScalars S
    IsBaseChange S (f.restrict (p := (L.chart i).restrictScalars R)
      (q := Q.restrictScalars R) (fun _ hx ↦ L.mapsTo_baseChange_chart S hf ht i hx)) := by
  let := chartPolynomialModule R M i
  have := isScalarTower_chartPolynomialModule R M i
  let := chartPolynomialModule S N i
  have := isScalarTower_chartPolynomialModule S N i
  let Q := ((L.baseChange S hf ht).chart i).restrictScalars S
  refine (IsBaseChange.restrict_iff_injective_and_injOn_and_eq_span
    (f := f) (P := (L.chart i).restrictScalars R) (Q := Q) (fun _ ↦ rfl)).mpr
    ⟨(L.isPure_chart_subtype i).lTensor_injective S, hf.liftBaseChange_injective.injOn, ?_⟩
  exact SetLike.coe_injective (L.coe_baseChange_chart S hf ht i)

@[simp] theorem baseChange_id :
    L.baseChange R (f := LinearMap.id) (IsBaseChange.ofEquiv (LinearEquiv.refl R M))
      (fun _ ↦ rfl) = L := by
  apply PolynomialLattices.ext
  intro i
  let := chartPolynomialModule R M i
  have := isScalarTower_chartPolynomialModule R M i
  apply SetLike.coe_injective
  refine (L.coe_baseChange_chart R (f := LinearMap.id)
    (IsBaseChange.ofEquiv (LinearEquiv.refl R M)) (fun _ ↦ rfl) i).trans ?_
  change (Submodule.span R (id '' ((L.chart i).restrictScalars R : Set M)) : Set M) = _
  rw [Set.image_id, Submodule.span_eq]
  rfl

/-- Two successive extensions agree with any realization of the
composite that agrees on the original module. -/
theorem baseChange_trans {A : Type u} [CommRing A] [Algebra R A] [Algebra S A]
    {P : Type u} [AddCommGroup P] [Module R P] [Module S P] [Module A P]
    [IsScalarTower R A P] [IsScalarTower S A P] [Module A[T;T⁻¹] P] [IsScalarTower A A[T;T⁻¹] P]
    {g : N →ₗ[S] P} (hg : IsBaseChange A g)
    (hu : ∀ x, g ((T 1 : S[T;T⁻¹]) • x) = (T 1 : A[T;T⁻¹]) • g x)
    {k : M →ₗ[R] P} (hk : IsBaseChange A k)
    (hv : ∀ x, k ((T 1 : R[T;T⁻¹]) • x) = (T 1 : A[T;T⁻¹]) • k x)
    (h : ∀ x, g (f x) = k x) :
    (L.baseChange S hf ht).baseChange A hg hu = L.baseChange A hk hv := by
  apply PolynomialLattices.ext
  intro i
  apply SetLike.coe_injective
  rw [coe_baseChange_chart, coe_baseChange_chart, coe_baseChange_chart,
    Submodule.span_image_span, Set.image_image]
  simp only [h]

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine
