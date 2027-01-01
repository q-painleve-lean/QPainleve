/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Morphism
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Connection

/-!
# Linearizing a semilinear map between glued polynomial lattices

The linearization goes from the pullback to the target. For an invertible
operator its inverse is the connection on the torus. Exact chart images give
an extension test for the linearization, even for different source and target
lattices in the same Laurent module.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R[T;T⁻¹] M] [AddCommGroup N] [Module R[T;T⁻¹] N]
    (L : PolynomialLattices R M) (K : PolynomialLattices R N) {q : Rˣ}
    (f : M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] N)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "E(" A ")" => ObjectProperty.FullSubcategory.obj (bundle A)
local notation "σL" => Functor.obj (pullback (Iso.hom (qShift R q))) E(L)
local notation "σ" => qShiftTorusSections R q E(L)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

local notation "op(" L "," K "," f ")" =>
  LinearMap.comp (LinearEquiv.toLinearMap (LinearEquiv.symm (gluedLaurentEquiv K)))
    (LinearMap.comp f (LinearEquiv.toLinearMap (gluedLaurentEquiv L)))

/-- Linearization in the intrinsic coordinates of the glued bundles on the torus. -/
def gluedLinearization : Γ(σL, U) →ₗ[Γ(P, U)] Γ(E(K), U) :=
  qShiftTorusLinearization R q op(L,K,f)

theorem gluedLinearization_qShiftTorusSections (z : Γ(E(L), U)) :
    L.gluedLinearization K f (σ z) = K.gluedLaurentEquiv.symm (f (L.gluedLaurentEquiv z)) :=
  qShiftTorusLinearization_apply R q _ z

@[simp] theorem gluedLaurentEquiv_gluedLinearization_qShiftTorusSections (z : Γ(E(L), U)) :
    K.gluedLaurentEquiv (L.gluedLinearization K f (σ z)) = f (L.gluedLaurentEquiv z) := by
  rw [gluedLinearization_qShiftTorusSections, LinearEquiv.apply_symm_apply]

private theorem bijective_transport_iff :
    Function.Bijective op(L,K,f) ↔ Function.Bijective f := by
  change Function.Bijective (K.gluedLaurentEquiv.symm ∘ f ∘ L.gluedLaurentEquiv) ↔ _
  rw [K.gluedLaurentEquiv.symm.bijective.of_comp_iff']
  exact L.gluedLaurentEquiv.bijective.of_comp_iff f

theorem bijective_gluedLinearization_iff :
    Function.Bijective (L.gluedLinearization K f) ↔ Function.Bijective f := by
  rw [gluedLinearization, bijective_qShiftTorusLinearization_iff]
  exact L.bijective_transport_iff K f

/-- Under the Laurent comparison the image of each pullback chart is just the
image of the original polynomial lattice by the semilinear map. -/
theorem gluedLaurentEquiv_image_gluedLinearization_chartRange (i : Fin 2) :
    K.gluedLaurentEquiv '' (L.gluedLinearization K f '' chartRange R σL i) =
      f '' (L.chart i : Set M) := by
  rw [← qShiftTorusSections_image_chartRange, ← L.gluedLaurentEquiv_image_chartRange]
  simp only [Set.image_image, gluedLaurentEquiv_gluedLinearization_qShiftTorusSections]

/-- A linearization extends precisely when the original operator preserves
both lattices. -/
theorem existsUnique_appₗ_eq_gluedLinearization_iff :
    (∃! φ : σL ⟶ E(K), φ.appₗ U = L.gluedLinearization K f) ↔
      ∀ i, Set.MapsTo f (L.chart i : Set M) (K.chart i : Set N) := by
  have := L.bundle.property.2
  have := K.bundle.property.2
  have := isQuasicoherent_pullback (qShift R q).hom E(L)
  rw [existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R K.bundle.property)]
  apply forall_congr'
  intro i
  rw [Set.mapsTo_iff_image_subset, Set.mapsTo_iff_image_subset,
    ← Set.image_subset_image_iff K.gluedLaurentEquiv.injective,
    gluedLaurentEquiv_image_gluedLinearization_chartRange, gluedLaurentEquiv_image_chartRange]

variable (hf : Function.Bijective f)

/-- Inverting the linearization gives the connection on torus sections. -/
def gluedConnection : Γ(E(K), U) ≃ₗ[Γ(P, U)] Γ(σL, U) :=
  (qShiftTorusConnectionEquiv R q E(L) E(K)).symm ⟨op(L,K,f),
    (L.bijective_transport_iff K f).mpr hf⟩

@[simp↓] theorem gluedConnection_symm_apply (z : Γ(σL, U)) :
    (L.gluedConnection K f hf).symm z = L.gluedLinearization K f z := by
  rw [gluedConnection, qShiftTorusConnectionEquiv_symm_symm_apply]
  rfl

@[simp] theorem gluedConnection_symm_toLinearMap :
    (L.gluedConnection K f hf).symm.toLinearMap = L.gluedLinearization K f := by
  exact LinearMap.ext (L.gluedConnection_symm_apply K f hf)

@[simp] theorem gluedConnection_gluedLinearization (z : Γ(σL, U)) :
    L.gluedConnection K f hf (L.gluedLinearization K f z) = z := by
  rw [← gluedConnection_symm_apply L K f hf, LinearEquiv.apply_symm_apply]

@[simp↓] theorem gluedLinearization_gluedConnection (z : Γ(E(K), U)) :
    L.gluedLinearization K f (L.gluedConnection K f hf z) = z := by
  rw [← gluedConnection_symm_apply L K f hf, LinearEquiv.symm_apply_apply]

theorem gluedConnection_apply_eq_iff (z : Γ(E(K), U)) (w : Γ(E(L), U)) :
    L.gluedConnection K f hf z = σ w ↔
      K.gluedLaurentEquiv z = f (L.gluedLaurentEquiv w) := by
  rw [← LinearEquiv.eq_symm_apply, gluedConnection_symm_apply,
    gluedLinearization_qShiftTorusSections, LinearEquiv.eq_symm_apply]

@[simp↓] theorem gluedConnection_gluedLaurentEquiv_symm_apply (z : M) :
    L.gluedConnection K f hf (K.gluedLaurentEquiv.symm (f z)) =
      σ (L.gluedLaurentEquiv.symm z) := by
  rw [gluedConnection_apply_eq_iff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The linearization extends to an isomorphism precisely when the semilinear
map is bijective on each pair of corresponding lattices. -/
theorem existsUnique_iso_appₗ_eq_gluedLinearization_iff_bijOn :
    (∃! φ : σL ≅ E(K), φ.hom.appₗ U = L.gluedLinearization K f) ↔
      ∀ i, Set.BijOn f (L.chart i : Set M) (K.chart i : Set N) := by
  have := L.bundle.property.2
  have := K.bundle.property.2
  have := isQuasicoherent_pullback (qShift R q).hom E(L)
  rw [existsUnique_iso_appₗ_inf_eq_iff_bijOn_chartRange R
    (fun i ↦ injective_restrict_qShift R q E(L) i
      (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R L.bundle.property i))
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R K.bundle.property)]
  apply forall_congr'
  intro i
  rw [← qShiftTorusSections_image_chartRange, ← L.gluedLaurentEquiv_image_chartRange,
    ← Set.bijOn_comp_iff (bijective_qShiftTorusSections R q E(L)).injective.injOn,
    ← Set.bijOn_comp_iff L.gluedLaurentEquiv.injective.injOn]
  have hK : Set.BijOn K.gluedLaurentEquiv (chartRange R E(K) i) (K.chart i : Set N) :=
    K.gluedLaurentEquiv.toEquiv.image_eq_iff_bijOn.mp (K.gluedLaurentEquiv_image_chartRange i)
  constructor
  · intro h
    simpa only [Function.comp_def, gluedLaurentEquiv_gluedLinearization_qShiftTorusSections]
      using hK.comp h
  · intro h
    have hi : Set.BijOn K.gluedLaurentEquiv.symm (K.chart i : Set N) (chartRange R E(K) i) :=
      K.gluedLaurentEquiv.toEquiv.bijOn_symm.mpr hK
    simpa only [Function.comp_def, gluedLinearization_qShiftTorusSections] using hi.comp h

/-- For an injective operator it suffices to test the two chart images. -/
theorem existsUnique_iso_appₗ_eq_gluedLinearization_iff (hf : Function.Injective f) :
    (∃! φ : σL ≅ E(K), φ.hom.appₗ U = L.gluedLinearization K f) ↔
      ∀ i, f '' (L.chart i : Set M) = (K.chart i : Set N) := by
  rw [existsUnique_iso_appₗ_eq_gluedLinearization_iff_bijOn]
  exact forall_congr' fun _ ↦ ⟨Set.BijOn.image_eq, fun h ↦ h ▸ hf.bijOn_image⟩

variable {M' N' : Type u}
    [AddCommGroup M'] [Module R[T;T⁻¹] M'] [AddCommGroup N'] [Module R[T;T⁻¹] N']
    (L' : PolynomialLattices R M') (K' : PolynomialLattices R N')
    (g : M' →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] N')

private theorem intertwines_transport_iff (φ : E(L) ⟶ E(L')) (ψ : E(K) ⟶ E(K')) :
    (∀ z, ψ.appₗ U (op(L,K,f) z) = op(L',K',g) (φ.appₗ U z)) ↔
      ∀ x, K.laurentMap K' ψ (f x) = g (L.laurentMap L' φ x) := by
  rw [L.gluedLaurentEquiv.surjective.forall]
  refine forall_congr' fun z ↦ ?_
  rw [laurentMap_gluedLaurentEquiv, laurentMap_apply, ← LinearEquiv.eq_symm_apply]
  simp only [Hom.appₗ_apply]
  rfl

/-- The square on the torus formed by two linearizations and two bundle
maps commutes exactly when the original semilinear square does. -/
theorem comp_gluedLinearization_eq_iff (φ : E(L) ⟶ E(L')) (ψ : E(K) ⟶ E(K')) :
    (ψ.appₗ U).comp (L.gluedLinearization K f) =
      (L'.gluedLinearization K' g).comp (((pullback (qShift R q).hom).map φ).appₗ U) ↔
      ∀ x, K.laurentMap K' ψ (f x) = g (L.laurentMap L' φ x) := by
  rw [gluedLinearization, gluedLinearization, comp_qShiftTorusLinearization_eq_iff]
  exact L.intertwines_transport_iff K f L' K' g φ ψ

/-- Inverting the two linearizations gives the horizontal square
for the connections, in the order `σ(φ) A = A' ψ`. -/
theorem comp_gluedConnection_eq_iff (hf : Function.Bijective f) (hg : Function.Bijective g)
    (φ : E(L) ⟶ E(L')) (ψ : E(K) ⟶ E(K')) :
    (((pullback (qShift R q).hom).map φ).appₗ U).comp (L.gluedConnection K f hf).toLinearMap =
      (L'.gluedConnection K' g hg).toLinearMap.comp (ψ.appₗ U) ↔
      ∀ x, K.laurentMap K' ψ (f x) = g (L.laurentMap L' φ x) := by
  rw [comp_qShiftTorusConnection_eq_iff, gluedConnection, gluedConnection,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact L.intertwines_transport_iff K f L' K' g φ ψ

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
