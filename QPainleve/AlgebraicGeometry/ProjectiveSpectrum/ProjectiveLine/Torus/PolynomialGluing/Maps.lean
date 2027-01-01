/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Lattice
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Quotient

/-! # Maps and two-sided twists of glued polynomial lattices -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R : Type u} [CommRing R] {M N V : Type u}
    [AddCommGroup M] [Module R[T;T⁻¹] M] [AddCommGroup N] [Module R[T;T⁻¹] N]
    [AddCommGroup V] [Module R[T;T⁻¹] V]
    (L : PolynomialLattices R M) (K : PolynomialLattices R N) (J : PolynomialLattices R V)
    (f : M →ₗ[R[T;T⁻¹]] N) (g : N →ₗ[R[T;T⁻¹]] V)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "E(" A ")" => ObjectProperty.FullSubcategory.obj (bundle A)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

private def overlapMap : L.toTorusLattices.obj.overlap →ₗ[Γ(P, U)]
    K.toTorusLattices.obj.overlap := by
  let := Module.compHom M (torusCoordinateAlgEquiv R 0).symm.toRingEquiv.toRingHom
  let := Module.compHom N (torusCoordinateAlgEquiv R 0).symm.toRingEquiv.toRingHom
  have := LinearMap.CompatibleSMul.of_compHom (M := M) (N := N)
    (σ := (torusCoordinateAlgEquiv R 0).symm.toRingEquiv.toRingHom)
    L.toTorusLattices_overlap_smul K.toTorusLattices_overlap_smul
  exact f.restrictScalars Γ(P, U)

/-- Write a Laurent-linear map in the intrinsic coordinates of the overlap. -/
def gluedTorusMap : Γ(E(L), U) →ₗ[Γ(P, U)] Γ(E(K), U) :=
  LinearEquiv.arrowCongr (gluedTorusEquiv R L.toTorusLattices).symm
    (gluedTorusEquiv R K.toTorusLattices).symm (L.overlapMap K f)

@[simp] theorem gluedLaurentEquiv_gluedTorusMap (x : Γ(E(L), U)) :
    K.gluedLaurentEquiv (L.gluedTorusMap K f x) = f (L.gluedLaurentEquiv x) := by
  rw [gluedLaurentEquiv_apply, gluedLaurentEquiv_apply]
  exact (gluedTorusEquiv R K.toTorusLattices).apply_symm_apply _

@[simp] theorem gluedTorusMap_id :
    L.gluedTorusMap L LinearMap.id = LinearMap.id := by
  exact LinearEquiv.conj_id (gluedTorusEquiv R L.toTorusLattices).symm

@[simp] theorem gluedTorusMap_comp :
    (K.gluedTorusMap J g) ∘ₗ (L.gluedTorusMap K f) = L.gluedTorusMap J (g ∘ₗ f) := by
  exact (LinearEquiv.arrowCongr_comp (gluedTorusEquiv R L.toTorusLattices).symm
    (gluedTorusEquiv R K.toTorusLattices).symm (gluedTorusEquiv R J.toTorusLattices).symm
    (L.overlapMap K f) (K.overlapMap J g)).symm

/-- A Laurent map extends uniquely exactly when it preserves both lattices. -/
theorem existsUnique_appₗ_eq_gluedTorusMap_iff_mapsTo_chart :
    (∃! φ : E(L) ⟶ E(K), φ.appₗ U = L.gluedTorusMap K f) ↔
      ∀ i, Set.MapsTo f (L.chart i : Set M) (K.chart i : Set N) := by
  have := L.bundle.property.2
  have := K.bundle.property.2
  rw [existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R K.bundle.property)]
  apply forall_congr'
  intro i
  rw [← L.gluedLaurentEquiv_image_chartRange, ← K.gluedLaurentEquiv_image_chartRange,
    Set.mapsTo_image_iff]
  simp only [Set.MapsTo, Function.comp_apply, ← L.gluedLaurentEquiv_gluedTorusMap K f,
    K.gluedLaurentEquiv.injective.mem_set_image]

variable (hf : ∀ i, Set.MapsTo f (L.chart i : Set M) (K.chart i : Set N))
    (hg : ∀ i, Set.MapsTo g (K.chart i : Set N) (J.chart i : Set V))

private def torusHom : L.toTorusLattices ⟶ K.toTorusLattices :=
  ObjectProperty.homMk ⟨L.overlapMap K f, by
    intro i
    rw [range_toTorusLattices_res, range_toTorusLattices_res]
    exact hf i⟩

/-- The extension of a Laurent-linear map respecting the two lattices. -/
def glueMap : E(L) ⟶ E(K) :=
  ((torusLatticeEquivalence R).inverse.map (L.torusHom K f hf)).hom

@[simp] theorem gluedLaurentEquiv_glueMap_app (x : Γ(E(L), U)) :
    K.gluedLaurentEquiv ((L.glueMap K f hf).app U x) = f (L.gluedLaurentEquiv x) := by
  rw [gluedLaurentEquiv_apply, gluedLaurentEquiv_apply]
  exact gluedTorusEquiv_naturality R L.toTorusLattices (L.torusHom K f hf) x

@[simp] theorem glueMap_appₗ :
    (L.glueMap K f hf).appₗ U = L.gluedTorusMap K f := by
  ext x
  apply K.gluedLaurentEquiv.injective
  rw [Hom.coe_appₗ, gluedLaurentEquiv_glueMap_app, gluedLaurentEquiv_gluedTorusMap]

theorem bijective_glueMap_app_iff :
    Function.Bijective ((L.glueMap K f hf).app U) ↔ Function.Bijective f := by
  rw [← K.gluedLaurentEquiv.bijective.of_comp_iff' (g := (L.glueMap K f hf).app U)]
  simp only [Function.comp_def, gluedLaurentEquiv_glueMap_app]
  exact L.gluedLaurentEquiv.bijective.of_comp_iff f

open CategoryTheory.Limits Function AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules in
/-- A glued map bijective on the torus has a relatively flat cokernel, with finite
projective sections compatible with arbitrary base change and no first cohomology. -/
theorem glueMap_shortExact_and_baseChange {R M N : Type u} [CommRing R]
    [AddCommGroup M] [Module R[T;T⁻¹] M] [AddCommGroup N] [Module R[T;T⁻¹] N]
    (L : PolynomialLattices R M) (K : PolynomialLattices R N) (f : M →ₗ[R[T;T⁻¹]] N)
    (h : ∀ i, Set.MapsTo f (L.chart i : Set M) (K.chart i : Set N)) (hf : Bijective f) :
    (ShortComplex.cokernelSequence (L.glueMap K f h)).ShortExact ∧
      (cokernel (L.glueMap K f h)).IsFlatOver (projectiveLine R ↘ Spec (.of R)) ∧
      Module.Finite R (Cohomology (cokernel (L.glueMap K f h)) 0) ∧
      Module.Projective R (Cohomology (cokernel (L.glueMap K f h)) 0) ∧
      Subsingleton (Cohomology (cokernel (L.glueMap K f h)) 1) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        Bijective (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
          (cokernel (L.glueMap K f h)) 0) := by
  apply shortExact_cokernelSequence_and_baseChange_of_bijective_app_inf R _
    L.bundle.property K.bundle.property
  exact (L.bijective_glueMap_app_iff K f h).mpr hf

theorem eq_glueMap_iff (φ : E(L) ⟶ E(K)) :
    φ = L.glueMap K f hf ↔ φ.appₗ U = L.gluedTorusMap K f := by
  refine ⟨fun h ↦ h ▸ L.glueMap_appₗ K f hf, fun h ↦ ?_⟩
  exact ((L.existsUnique_appₗ_eq_gluedTorusMap_iff_mapsTo_chart K f).mpr hf).unique h
    (L.glueMap_appₗ K f hf)

@[simp] theorem glueMap_id :
    L.glueMap L LinearMap.id (fun _ _ h ↦ h) = 𝟙 E(L) := by
  exact congrArg (fun φ ↦ φ.hom) ((torusLatticeEquivalence R).inverse.map_id L.toTorusLattices)

@[simp] theorem glueMap_comp :
    L.glueMap K f hf ≫ K.glueMap J g hg =
      L.glueMap J (g ∘ₗ f) (fun i ↦ (hg i).comp (hf i)) := by
  exact congrArg (fun φ ↦ φ.hom) ((torusLatticeEquivalence R).inverse.map_comp
    (L.torusHom K f hf) (K.torusHom J g hg)).symm

section Twist

variable {M' N' : Type u}
    [AddCommGroup M'] [Module R[T;T⁻¹] M'] [AddCommGroup N'] [Module R[T;T⁻¹] N']
    (L' : PolynomialLattices R M') (K' : PolynomialLattices R N')
    (e : M ≃ₗ[R[T;T⁻¹]] N) (e' : M' ≃ₗ[R[T;T⁻¹]] N') (a b : ℤ)
    (f' : M →ₗ[R[T;T⁻¹]] M') (g' : N →ₗ[R[T;T⁻¹]] N')

local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "X" => affineCoordinateUnit R (V := U) inf_le_left inf_le_right

private theorem bijOn_iff (i : Fin 2) (n : ℤ) :
    Set.BijOn (fun s ↦ X ^ n • L.gluedTorusMap K e.toLinearMap s)
      (chartRange R E(L) i) (chartRange R E(K) i) ↔
      (fun z ↦ (T n : R[T;T⁻¹]) • e z) '' (L.chart i : Set M) = (K.chart i : Set N) := by
  let g := fun s ↦ X ^ n • L.gluedTorusMap K e.toLinearMap s
  have hc : K.gluedLaurentEquiv ∘ g =
      (fun z ↦ (T n : R[T;T⁻¹]) • e z) ∘ L.gluedLaurentEquiv := by
    funext s
    dsimp only [g, Function.comp_apply]
    erw [← laurentModule_T_smul R E(K), K.gluedLaurentEquiv.map_smul,
      gluedLaurentEquiv_gluedTorusMap]
    rfl
  have hi : Function.Injective g := by
    refine (MulAction.injective (X ^ n)).comp ?_
    intro y z h
    apply L.gluedLaurentEquiv.injective
    apply e.injective
    simpa using congrArg K.gluedLaurentEquiv h
  rw [← K.gluedLaurentEquiv_image_chartRange, ← L.gluedLaurentEquiv_image_chartRange,
    ← Set.image_comp, ← hc, Set.image_comp,
    K.gluedLaurentEquiv.injective.image_injective.eq_iff]
  exact ⟨Set.BijOn.image_eq, fun h ↦ h ▸ hi.bijOn_image⟩

/-- A Laurent equivalence identifies the twist by `a[0] + b[∞]` with the
second bundle precisely for these two weighted chart equalities. -/
theorem existsUnique_twistIso_iff_chart_image_eq :
    (∃! φ : E(L) ⊗ 𝒪(a + b) ≅ E(K),
      φ.hom.appₗ U = (L.gluedTorusMap K e.toLinearMap) ∘ₗ
        (untwistOnTorus R E(L) a b).toLinearMap) ↔
      (fun z ↦ (T (-a) : R[T;T⁻¹]) • e z) '' (L.chart 0 : Set M) = (K.chart 0 : Set N) ∧
      (fun z ↦ (T b : R[T;T⁻¹]) • e z) '' (L.chart 1 : Set M) = (K.chart 1 : Set N) := by
  have := L.bundle.property.2
  have := K.bundle.property.2
  rw [existsUnique_iso_appₗ_eq_comp_untwistOnTorus_iff R a b _
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R L.bundle.property)
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R K.bundle.property),
    bijOn_iff, bijOn_iff]

variable (h₀ : (fun z ↦ (T (-a) : R[T;T⁻¹]) • e z) '' (L.chart 0 : Set M) = (K.chart 0 : Set N))
    (h₁ : (fun z ↦ (T b : R[T;T⁻¹]) • e z) '' (L.chart 1 : Set M) = (K.chart 1 : Set N))

/-- The unique comparison induced by the specified Laurent equivalence
in the torus trivialization for the two marked divisors. -/
def twistIso : E(L) ⊗ 𝒪(a + b) ≅ E(K) :=
  ((L.existsUnique_twistIso_iff_chart_image_eq K e a b).mpr ⟨h₀, h₁⟩).choose

@[simp] theorem twistIso_hom_appₗ :
    (L.twistIso K e a b h₀ h₁).hom.appₗ U =
      (L.gluedTorusMap K e.toLinearMap) ∘ₗ (untwistOnTorus R E(L) a b).toLinearMap :=
  ((L.existsUnique_twistIso_iff_chart_image_eq K e a b).mpr ⟨h₀, h₁⟩).choose_spec.1

@[simp] theorem gluedLaurentEquiv_twistIso_hom_app (s : Γ(E(L) ⊗ 𝒪(a + b), U)) :
    K.gluedLaurentEquiv ((L.twistIso K e a b h₀ h₁).hom.app U s) =
      e (L.gluedLaurentEquiv (untwistOnTorus R E(L) a b s)) := by
  rw [← Hom.coe_appₗ, twistIso_hom_appₗ, LinearMap.comp_apply, gluedLaurentEquiv_gluedTorusMap]
  rfl

@[simp] theorem gluedLaurentEquiv_untwistOnTorus_twistIso_inv_app (s : Γ(E(K), U)) :
    L.gluedLaurentEquiv (untwistOnTorus R E(L) a b ((L.twistIso K e a b h₀ h₁).inv.app U s)) =
      e.symm (K.gluedLaurentEquiv s) := by
  rw [LinearEquiv.eq_symm_apply, ← gluedLaurentEquiv_twistIso_hom_app L K e a b h₀ h₁,
    Iso.modules_inv_hom_id_app_apply]

theorem eq_twistIso_iff (φ : E(L) ⊗ 𝒪(a + b) ≅ E(K)) :
    φ = L.twistIso K e a b h₀ h₁ ↔
      φ.hom.appₗ U = (L.gluedTorusMap K e.toLinearMap) ∘ₗ
        (untwistOnTorus R E(L) a b).toLinearMap := by
  refine ⟨fun h ↦ h ▸ L.twistIso_hom_appₗ K e a b h₀ h₁, fun h ↦ ?_⟩
  exact ((L.existsUnique_twistIso_iff_chart_image_eq K e a b).mpr ⟨h₀, h₁⟩).unique h
    (L.twistIso_hom_appₗ K e a b h₀ h₁)

@[simp] theorem twistIso_inv_appₗ :
    (L.twistIso K e a b h₀ h₁).inv.appₗ U =
      (untwistOnTorus R E(L) a b).symm.toLinearMap ∘ₗ K.gluedTorusMap L e.symm.toLinearMap := by
  ext x
  apply (untwistOnTorus R E(L) a b).injective
  apply L.gluedLaurentEquiv.injective
  rw [Hom.coe_appₗ, gluedLaurentEquiv_untwistOnTorus_twistIso_inv_app, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, gluedLaurentEquiv_gluedTorusMap]
  rfl

variable (h₀' : (fun z ↦ (T (-a) : R[T;T⁻¹]) • e' z) '' (L'.chart 0 : Set M') =
      (K'.chart 0 : Set N'))
    (h₁' : (fun z ↦ (T b : R[T;T⁻¹]) • e' z) '' (L'.chart 1 : Set M') = (K'.chart 1 : Set N'))
    (hf' : ∀ i, Set.MapsTo f' (L.chart i : Set M) (L'.chart i : Set M'))
    (hg' : ∀ i, Set.MapsTo g' (K.chart i : Set N) (K'.chart i : Set N'))
    (h : ∀ x, e' (f' x) = g' (e x))

include h

/-- A commuting square of Laurent maps extends to the two bundles
after twisting the source by the same two marked divisors. -/
@[reassoc] theorem twistIso_hom_naturality :
    L.glueMap L' f' hf' ▷ 𝒪(a + b) ≫ (L'.twistIso K' e' a b h₀' h₁').hom =
      (L.twistIso K e a b h₀ h₁).hom ≫ K.glueMap K' g' hg' := by
  apply (L.twistIso K e a b h₀ h₁).inv_comp_eq.mp
  apply (K.eq_glueMap_iff K' g' hg' _).mpr
  ext z
  apply K'.gluedLaurentEquiv.injective
  simp only [Hom.coe_appₗ, Hom.comp_app, ConcreteCategory.comp_apply,
    gluedLaurentEquiv_twistIso_hom_app, untwistOnTorus_naturality,
    gluedLaurentEquiv_glueMap_app, gluedLaurentEquiv_untwistOnTorus_twistIso_inv_app,
    h, LinearEquiv.apply_symm_apply, gluedLaurentEquiv_gluedTorusMap]

@[reassoc] theorem twistIso_inv_naturality :
    (L.twistIso K e a b h₀ h₁).inv ≫ L.glueMap L' f' hf' ▷ 𝒪(a + b) =
      K.glueMap K' g' hg' ≫ (L'.twistIso K' e' a b h₀' h₁').inv := by
  symm
  rw [Iso.comp_inv_eq, Category.assoc, twistIso_hom_naturality L K L' K' e e' a b
    f' g' h₀ h₁ h₀' h₁' hf' hg' h, Iso.inv_hom_id_assoc]

end Twist

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
