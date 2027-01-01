/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Lattice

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

/-- Write a Laurent-linear map in the intrinsic coordinates of the overlap. -/
def gluedTorusMap : Γ(E(L), U) →ₗ[Γ(P, U)] Γ(E(K), U) where
  toFun x := K.gluedLaurentEquiv.symm (f (L.gluedLaurentEquiv x))
  map_add' x y := by simp
  map_smul' r x := by
    obtain ⟨p, rfl⟩ := (torusCoordinateAlgEquiv R 0).surjective r
    simp only [RingHom.id_apply, ← laurentModuleAt_smul]
    erw [L.gluedLaurentEquiv.map_smul, f.map_smul, K.gluedLaurentEquiv.symm.map_smul]

@[simp] theorem gluedLaurentEquiv_gluedTorusMap (x : Γ(E(L), U)) :
    K.gluedLaurentEquiv (L.gluedTorusMap K f x) = f (L.gluedLaurentEquiv x) :=
  K.gluedLaurentEquiv.apply_symm_apply _

@[simp] theorem gluedTorusMap_id :
    L.gluedTorusMap L LinearMap.id = LinearMap.id := by
  ext x
  apply L.gluedLaurentEquiv.injective
  simp

@[simp] theorem gluedTorusMap_comp :
    (K.gluedTorusMap J g) ∘ₗ (L.gluedTorusMap K f) = L.gluedTorusMap J (g ∘ₗ f) := by
  ext x
  apply J.gluedLaurentEquiv.injective
  simp

/-- A Laurent map extends uniquely exactly when it preserves both lattices. -/
theorem existsUnique_appₗ_eq_gluedTorusMap_iff :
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

/-- The extension of a Laurent-linear map respecting the two lattices. -/
def glueMap : E(L) ⟶ E(K) :=
  ((L.existsUnique_appₗ_eq_gluedTorusMap_iff K f).mpr hf).choose

@[simp] theorem glueMap_appₗ :
    (L.glueMap K f hf).appₗ U = L.gluedTorusMap K f :=
  ((L.existsUnique_appₗ_eq_gluedTorusMap_iff K f).mpr hf).choose_spec.1

@[simp] theorem gluedLaurentEquiv_glueMap_app (x : Γ(E(L), U)) :
    K.gluedLaurentEquiv ((L.glueMap K f hf).app U x) = f (L.gluedLaurentEquiv x) := by
  rw [← Hom.coe_appₗ, glueMap_appₗ, gluedLaurentEquiv_gluedTorusMap]

theorem bijective_glueMap_app_iff :
    Function.Bijective ((L.glueMap K f hf).app U) ↔ Function.Bijective f := by
  rw [← K.gluedLaurentEquiv.bijective.of_comp_iff' (g := (L.glueMap K f hf).app U)]
  simp only [Function.comp_def, gluedLaurentEquiv_glueMap_app]
  exact L.gluedLaurentEquiv.bijective.of_comp_iff f

theorem eq_glueMap_iff (φ : E(L) ⟶ E(K)) :
    φ = L.glueMap K f hf ↔ φ.appₗ U = L.gluedTorusMap K f := by
  refine ⟨fun h ↦ h ▸ L.glueMap_appₗ K f hf, fun h ↦ ?_⟩
  exact ((L.existsUnique_appₗ_eq_gluedTorusMap_iff K f).mpr hf).unique h
    (L.glueMap_appₗ K f hf)

@[simp] theorem glueMap_id :
    L.glueMap L LinearMap.id (fun _ _ h ↦ h) = 𝟙 E(L) := by
  symm
  erw [eq_glueMap_iff, gluedTorusMap_id]
  ext x
  rw [Hom.coe_appₗ, Hom.id_app, ConcreteCategory.id_apply, LinearMap.id_apply]

@[simp] theorem glueMap_comp :
    L.glueMap K f hf ≫ K.glueMap J g hg =
      L.glueMap J (g ∘ₗ f) (fun i ↦ (hg i).comp (hf i)) := by
  rw [eq_glueMap_iff]
  ext x
  rw [Hom.coe_appₗ, Hom.comp_app, ConcreteCategory.comp_apply, ← Hom.coe_appₗ,
    ← Hom.coe_appₗ, glueMap_appₗ, glueMap_appₗ, ← gluedTorusMap_comp, LinearMap.comp_apply]

section Twist

variable (e : M ≃ₗ[R[T;T⁻¹]] N) (a b : ℤ)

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
theorem existsUnique_iso_appₗ_eq_gluedTorusMap_untwist_iff :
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
  ((L.existsUnique_iso_appₗ_eq_gluedTorusMap_untwist_iff K e a b).mpr ⟨h₀, h₁⟩).choose

@[simp] theorem twistIso_hom_appₗ :
    (L.twistIso K e a b h₀ h₁).hom.appₗ U =
      (L.gluedTorusMap K e.toLinearMap) ∘ₗ (untwistOnTorus R E(L) a b).toLinearMap :=
  ((L.existsUnique_iso_appₗ_eq_gluedTorusMap_untwist_iff K e a b).mpr ⟨h₀, h₁⟩).choose_spec.1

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

end Twist

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
