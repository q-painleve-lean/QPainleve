/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.BaseChange
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Extension

/-!
# Comparing pullback and gluing

A map defined on the original common module determines at most one
bundle map after a change of coefficients. Existence is tested on the
two original lattices. For an extension of coefficients, equality with
the two new spans detects an isomorphism.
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

variable {N : Type u} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module S[T;T⁻¹] N] [IsScalarTower S S[T;T⁻¹] N]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (ht : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • f x)

variable (K : PolynomialLattices S N)

omit [IsScalarTower R S N] in
private theorem app_pullbackLaurent_iff (g : Γ(V, U(S)) →ₗ[S[T;T⁻¹]] N)
    (hg : ∀ x, g (L.pullbackLaurent S x) = f x) (φ : V ⟶ E(S,K)) :
    (∀ x, K.gluedLaurentEquiv (φ.app U(S) (L.pullbackLaurent S x)) = f x) ↔
      ∀ y, K.gluedLaurentEquiv (φ.app U(S) y) = g y := by
  let := sectionsBaseModule S V U(S)
  let := Module.compHom Γ(V, U(S)) (algebraMap R S)
  let := sectionsBaseModule S E(S,K) U(S)
  have := IsScalarTower.of_compHom R S Γ(V, U(S))
  have := isScalarTower_laurentModule S V
  have := isScalarTower_laurentModule S E(S,K)
  let a : Γ(V, U(S)) →ₗ[S] Γ(E(S,K), U(S)) :=
    (((sectionsBasePresheafFunctor S).map φ).app (Opposite.op U(S))).hom
  let b := (K.gluedLaurentEquiv.restrictScalars S).toLinearMap.comp a
  refine ⟨fun h ↦ ?_, fun h x ↦ (h _).trans (hg x)⟩
  exact LinearMap.congr_fun ((L.isBaseChange_pullbackLaurent S).algHom_ext b
    (g.restrictScalars S) fun x ↦ (h x).trans (hg x).symm)

include ht in
/-- Extension into any glued target is detected on the original lattices.
The target module need not be the extension of the source. -/
theorem existsUnique_app_pullbackLaurent_iff :
    (∃! φ : V ⟶ E(S,K), ∀ x,
      K.gluedLaurentEquiv (φ.app U(S) (L.pullbackLaurent S x)) = f x) ↔
      ∀ i, Set.MapsTo f (L.chart i) (K.chart i) := by
  let := sectionsBaseModule S V U(S)
  let := Module.compHom Γ(V, U(S)) (algebraMap R S)
  have := IsScalarTower.of_compHom R S Γ(V, U(S))
  have := isScalarTower_laurentModule S V
  let g := (L.isBaseChange_pullbackLaurent S).laurentLift
    (u := fun x ↦ (T 1 : R[T;T⁻¹]) • x) (L.pullbackLaurent_T_smul S 1) ht
  have hg (x) : g (L.pullbackLaurent S x) = f x := IsBaseChange.laurentLift_apply ..
  simp only [L.app_pullbackLaurent_iff S K g hg]
  rw [K.existsUnique_app_iff_mapsTo]
  refine forall_congr' fun i ↦ ?_
  let := chartPolynomialModule S N i
  have := isScalarTower_chartPolynomialModule S N i
  rw [chartRange_pullback_eq_span_pullbackLaurent, Set.mapsTo_iff_image_subset]
  change g.restrictScalars S '' _ ⊆ ((K.chart i).restrictScalars S : Set N) ↔ _
  rw [Submodule.image_span_subset]
  simp only [Set.forall_mem_image, LinearMap.coe_restrictScalars, hg]
  rfl

include hf ht in
/-- A coefficient extension identifies the pulled back bundle with the
new gluing precisely when the original lattices generate the new ones. -/
theorem existsUnique_iso_pullbackLaurent_iff :
    (∃! φ : V ≅ E(S,K), ∀ x,
      K.gluedLaurentEquiv (φ.hom.app U(S) (L.pullbackLaurent S x)) = f x) ↔
      ∀ i, (Submodule.span S (f '' (L.chart i : Set M)) : Set N) = K.chart i := by
  have hm := injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree S
    (isFiniteLocallyFree_pullback π
      ((torusLatticeEquivalence R).inverse.obj L.toTorusLattices).property)
  have he := K.existsUnique_iso_iff_image_eq hm (L.pullbackLaurentEquiv S hf ht)
  simp only [L.app_pullbackLaurent_iff S K (L.pullbackLaurentEquiv S hf ht).toLinearMap
    (L.pullbackLaurentEquiv_apply S hf ht)]
  simpa only [LinearEquiv.coe_toLinearMap, pullbackLaurentEquiv_image_chartRange] using he

/-- The comparison prescribed on the Laurent module extends uniquely
exactly when the target is the base change of the source lattice pair. -/
theorem existsUnique_iso_pullbackLaurent_iff_baseChange_eq :
    (∃! φ : V ≅ E(S,K), ∀ x,
      K.gluedLaurentEquiv (φ.hom.app U(S) (L.pullbackLaurent S x)) = f x) ↔
      L.baseChange S hf ht = K := by
  rw [existsUnique_iso_pullbackLaurent_iff S L hf ht K]
  simp only [← L.coe_baseChange_chart S hf ht]
  exact ⟨fun h ↦ PolynomialLattices.ext fun i ↦ SetLike.coe_injective (h i),
    fun h i ↦ by rw [h]⟩

variable (hc : ∀ i, (Submodule.span S (f '' (L.chart i : Set M)) : Set N) = K.chart i)

/-- The comparison between pullback of a gluing and gluing the two
extended lattices. It uses no choice of basis or of splittings. -/
def pullbackIso : V ≅ E(S,K) :=
  ((L.existsUnique_iso_pullbackLaurent_iff S hf ht K).mpr hc).choose

@[simp] theorem gluedLaurentEquiv_pullbackIso_hom_app (y : Γ(V, U(S))) :
    K.gluedLaurentEquiv ((L.pullbackIso S hf ht K hc).hom.app U(S) y) =
      L.pullbackLaurentEquiv S hf ht y := by
  exact (L.app_pullbackLaurent_iff S K (L.pullbackLaurentEquiv S hf ht).toLinearMap
    (L.pullbackLaurentEquiv_apply S hf ht) _).mp
    ((L.existsUnique_iso_pullbackLaurent_iff S hf ht K).mpr hc).choose_spec.1 y

@[simp] theorem pullbackLaurentEquiv_pullbackIso_inv_app (y : Γ(E(S,K), U(S))) :
    L.pullbackLaurentEquiv S hf ht ((L.pullbackIso S hf ht K hc).inv.app U(S) y) =
      K.gluedLaurentEquiv y := by
  rw [← L.gluedLaurentEquiv_pullbackIso_hom_app S hf ht K hc,
    Iso.modules_inv_hom_id_app_apply]

/-- On each original generator the comparison recovers the prescribed module map. -/
@[simp↓] theorem pullbackIso_hom_app_pullbackLaurent (x : M) :
    (L.pullbackIso S hf ht K hc).hom.app U(S) (L.pullbackLaurent S x) =
      K.gluedLaurentEquiv.symm (f x) := by
  rw [LinearEquiv.eq_symm_apply, gluedLaurentEquiv_pullbackIso_hom_app, pullbackLaurentEquiv_apply]

/-- The inverse sends images of original coordinates back to their pullback sections. -/
@[simp↓] theorem pullbackIso_inv_app_gluedLaurentEquiv_symm (x : M) :
    (L.pullbackIso S hf ht K hc).inv.app U(S) (K.gluedLaurentEquiv.symm (f x)) =
      L.pullbackLaurent S x := by
  rw [← L.pullbackIso_hom_app_pullbackLaurent S hf ht K hc]
  exact (L.pullbackIso S hf ht K hc).modules_hom_inv_id_app_apply U(S) _

section

variable {M' N' : Type u} [AddCommGroup M'] [Module R M'] [Module R[T;T⁻¹] M']
    [IsScalarTower R R[T;T⁻¹] M'] [AddCommGroup N'] [Module R N'] [Module S N']
    [IsScalarTower R S N'] [Module S[T;T⁻¹] N'] [IsScalarTower S S[T;T⁻¹] N']
    {L' : PolynomialLattices R M'} {K' : PolynomialLattices S N'}
    {g : M' →ₗ[R] N'} (hg : IsBaseChange S g)
    (hu : ∀ x, g ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • g x)
    (hd : ∀ i, (Submodule.span S (g '' (L'.chart i : Set M')) : Set N') = K'.chart i)

/-- The comparisons commute with every square that commutes on the
original Laurent module. All four arrows here are maps of bundles. -/
@[reassoc] theorem pullbackIso_hom_naturality
    (φ : E(R,L) ⟶ E(R,L')) (ψ : E(S,K) ⟶ E(S,K'))
    (h : ∀ x, K'.gluedLaurentEquiv (ψ.app U(S) (K.gluedLaurentEquiv.symm (f x))) =
      g (L'.gluedLaurentEquiv (φ.app U(R) (L.gluedLaurentEquiv.symm x)))) :
    (pullback π).map φ ≫ (L'.pullbackIso S hg hu K' hd).hom =
      (L.pullbackIso S hf ht K hc).hom ≫ ψ := by
  apply L.pullbackLaurent_hom_ext S
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree S
      ((torusLatticeEquivalence S).inverse.obj K'.toTorusLattices).property)
  intro x
  apply K'.gluedLaurentEquiv.injective
  rw [Hom.comp_app, ConcreteCategory.comp_apply, Hom.comp_app, ConcreteCategory.comp_apply,
    pullbackLaurent_naturality S L L' φ,
    L.pullbackIso_hom_app_pullbackLaurent S hf ht K hc,
    gluedLaurentEquiv_pullbackIso_hom_app, pullbackLaurentEquiv_apply, h]

end

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine
