/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
import QPainleve.RingTheory.Localization.Defs
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Semilinear maps on localized modules -/

public section

namespace IsLocalizedModule

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module A N] {p : Submonoid R} {q : Submonoid A}
    {M' N' : Type*} [AddCommMonoid M'] [AddCommMonoid N'] [Module R M'] [Module A N']
    (S B : Type*) [CommSemiring S] [CommSemiring B] [Algebra R S] [Algebra A B]
    [IsLocalization p S] [IsLocalization q B]
    [Module S M'] [IsScalarTower R S M'] [Module B N'] [IsScalarTower A B N']
    (f : M →ₗ[R] M') (g : N →ₗ[A] N') [IsLocalizedModule p f]
    {σ : R →+* A} (h : p ≤ q.comap σ) (F : M →ₛₗ[σ] N)

attribute [local instance] IsLocalization.map_compTriple

/-- The extension of a semilinear map to localized modules. -/
noncomputable def mapSemilinear : M' →ₛₗ[(IsLocalization.map B σ h : S →+* B)] N' :=
  (isBaseChange p S f).liftₛₗ (IsLocalization.map B σ h)
    (LinearMap.changeRingHom ((algebraMap A B).comp σ)
      (fun r x ↦ (algebraMap_smul B (σ r) x).symm) (g.comp F))

@[simp]
theorem mapSemilinear_apply (x : M) :
    mapSemilinear S B f g h F (f x) = g (F x) := by
  simp only [mapSemilinear, IsBaseChange.liftₛₗ_apply, LinearMap.changeRingHom_apply,
    LinearMap.comp_apply]

/-- A semilinear extension is determined by the unlocalized vectors. -/
theorem eq_mapSemilinear_iff (G : M' →ₛₗ[(IsLocalization.map B σ h : S →+* B)] N') :
    G = mapSemilinear S B f g h F ↔ ∀ x, G (f x) = g (F x) := by
  simp only [mapSemilinear, IsBaseChange.eq_liftₛₗ_iff, LinearMap.changeRingHom_apply,
    LinearMap.comp_apply]

variable [IsLocalizedModule q g]

@[simp]
theorem mapSemilinear_mk' (x : M) (s : p) :
    mapSemilinear S B f g h F (mk' f x s) = mk' g (F x) (⟨σ s, h s.prop⟩ : q) := by
  rw [eq_comm, mk'_eq_iff, ← mapSemilinear_apply S B f g h F, ← mk'_cancel' f x s,
    Submonoid.smul_def, Submonoid.smul_def, ← algebraMap_smul S, map_smulₛₗ,
    IsLocalization.map_eq, algebraMap_smul]

/-- Surjectivity localizes when every target denominator divides an image. -/
theorem mapSemilinear_surjective
    (hs : ∀ t ∈ q, ∃ r ∈ p, t ∣ σ r)
    (hf : Function.Surjective F) :
    Function.Surjective (mapSemilinear S B f g h F) := by
  intro b
  obtain ⟨⟨y, t⟩, rfl⟩ := mk'_surjective q g b
  obtain ⟨r, hr, c, hc⟩ := hs t t.prop
  obtain ⟨x, hx⟩ := hf (c • y)
  refine ⟨mk' f x (⟨r, hr⟩ : p), ?_⟩
  rw [mapSemilinear_mk', hx, Function.uncurry_apply_pair, mk'_eq_iff, map_smul]
  change c • g y = σ r • mk' g y t
  rw [hc, mul_comm, mul_smul, ← Submonoid.smul_def, mk'_cancel']

/-- Injectivity localizes when every target denominator divides an image. -/
theorem mapSemilinear_injective
    (hs : ∀ t ∈ q, ∃ r ∈ p, t ∣ σ r)
    (hf : Function.Injective F) :
    Function.Injective (mapSemilinear S B f g h F) := by
  intro a b
  obtain ⟨⟨x, s⟩, rfl⟩ := mk'_surjective p f a
  obtain ⟨⟨y, t⟩, rfl⟩ := mk'_surjective p f b
  simp only [Function.uncurry_apply_pair, mapSemilinear_mk', mk'_eq_mk'_iff]
  rintro ⟨r, hr⟩
  obtain ⟨u, hu, c, hc⟩ := hs r r.prop
  refine ⟨⟨u, hu⟩, hf ?_⟩
  rw [mul_comm] at hc
  simpa only [Submonoid.smul_def, map_smulₛₗ, hc, mul_smul] using congrArg (c • ·) hr

/-- A semilinear bijection induces a unique semilinear bijection for any
compatible scalar extension to the localizations. -/
theorem existsUnique_bijective_semilinear (hm : p ≤ q.comap σ)
    (hs : ∀ t ∈ q, ∃ r ∈ p, t ∣ σ r)
    (hf : Function.Bijective F) {τ : S →+* B}
    (ht : ∀ a, τ (algebraMap R S a) = algebraMap A B (σ a)) :
    ∃! G : M' →ₛₗ[τ] N', Function.Bijective G ∧ ∀ x, g (F x) = G (f x) := by
  rw [← IsLocalization.map_unique hm τ ht]
  exact ⟨mapSemilinear S B f g hm F, ⟨⟨mapSemilinear_injective S B f g hm F hs hf.1,
    mapSemilinear_surjective S B f g hm F hs hf.2⟩,
    fun x ↦ (mapSemilinear_apply S B f g hm F x).symm⟩,
    fun G hG ↦ (eq_mapSemilinear_iff S B f g hm F G).mpr fun x ↦ (hG.2 x).symm⟩

/-- For an exact image of the denominators the cofinality hypothesis
in semilinear extension is automatic. -/
theorem existsUnique_bijective_semilinear_of_map_eq (hm : p.map σ = q)
    (hf : Function.Bijective F) {τ : S →+* B}
    (ht : ∀ a, τ (algebraMap R S a) = algebraMap A B (σ a)) :
    ∃! G : M' →ₛₗ[τ] N', Function.Bijective G ∧ ∀ x, g (F x) = G (f x) := by
  refine existsUnique_bijective_semilinear S B f g F
    (Submonoid.map_le_iff_le_comap.mp hm.le) ?_ hf ht
  intro t ht
  obtain ⟨r, hr, rfl⟩ := hm.ge ht
  exact ⟨r, hr, dvd_refl _⟩

end IsLocalizedModule
