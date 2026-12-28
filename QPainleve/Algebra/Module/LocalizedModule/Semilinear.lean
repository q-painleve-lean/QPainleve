/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! # Semilinear maps on localized modules -/

public section

namespace IsLocalizedModule

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module A N] {p : Submonoid R} {q : Submonoid A}
    {M' N' : Type*} [AddCommMonoid M'] [AddCommMonoid N'] [Module R M'] [Module A N']
    (S B : Type*) [CommSemiring S] [CommSemiring B] [Algebra R S] [Algebra A B]
    [IsLocalization p S] [IsLocalization q B]
    [Module S M'] [IsScalarTower R S M'] [Module B N'] [IsScalarTower A B N']
    (f : M →ₗ[R] M') (g : N →ₗ[A] N') [IsLocalizedModule p f] [IsLocalizedModule q g]
    {σ : R →+* A} (h : p ≤ q.comap σ) (F : M →ₛₗ[σ] N)

private theorem exists_mapSemilinear :
    ∃ G : M' →ₛₗ[(IsLocalization.map B σ h : S →+* B)] N',
      ∀ (x : M) (s : p), G (mk' f x s) = mk' g (F x) (⟨σ s, h s.prop⟩ : q) := by
  let d : p → q := fun s ↦ ⟨σ s, h s.prop⟩
  let u := Function.uncurry (mk' f : M → p → M')
  let v : M × p → N' := fun a ↦ mk' g (F a.1) (d a.2)
  have hv : Function.FactorsThrough v u := by
    rintro ⟨x, s⟩ ⟨y, t⟩ he
    obtain ⟨r, hr⟩ := (mk'_eq_mk'_iff f x y s t).mp he
    apply (mk'_eq_mk'_iff g (F x) (F y) (d s) (d t)).mpr
    exact ⟨d r, by simpa only [Submonoid.smul_def, d, map_smulₛₗ] using congrArg F hr⟩
  let G := Function.extend u v (fun _ ↦ 0)
  have hg (x : M) (s : p) : G (mk' f x s) = mk' g (F x) (d s) :=
    hv.extend_apply _ (x, s)
  refine ⟨{ toFun := G, map_add' := ?_, map_smul' := ?_ }, hg⟩
  · intro a b
    obtain ⟨⟨x, s⟩, rfl⟩ := mk'_surjective p f a
    obtain ⟨⟨y, t⟩, rfl⟩ := mk'_surjective p f b
    have hd : d (s * t) = d s * d t := Subtype.ext (map_mul σ (s : R) (t : R))
    simp only [Function.uncurry_apply_pair, mk'_add_mk', hg, hd, map_add,
      Submonoid.smul_def, map_smulₛₗ]
    rfl
  · intro a b
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq p a
    obtain ⟨⟨y, t⟩, rfl⟩ := mk'_surjective p f b
    have hd : d (s * t) = d s * d t := Subtype.ext (map_mul σ (s : R) (t : R))
    simp only [Function.uncurry_apply_pair, mk'_smul_mk', hg, hd, map_smulₛₗ,
      IsLocalization.map_mk']
    rfl

/-- Localize a semilinear map, sending numerator and denominator through the module
and scalar maps respectively. No injectivity of either localization is needed. -/
noncomputable def mapSemilinear : M' →ₛₗ[(IsLocalization.map B σ h : S →+* B)] N' :=
  (exists_mapSemilinear S B f g h F).choose

@[simp]
theorem mapSemilinear_mk' (x : M) (s : p) :
    mapSemilinear S B f g h F (mk' f x s) = mk' g (F x) (⟨σ s, h s.prop⟩ : q) :=
  (exists_mapSemilinear S B f g h F).choose_spec x s

@[simp]
theorem mapSemilinear_apply (x : M) :
    mapSemilinear S B f g h F (f x) = g (F x) := by
  have he : (⟨σ (↑(1 : p)), h (1 : p).prop⟩ : q) = 1 := Subtype.ext (map_one σ)
  rw [← mk'_one (S := p) f x, mapSemilinear_mk', he, mk'_one]

/-- A semilinear extension is determined by the unlocalized vectors. -/
theorem eq_mapSemilinear_iff (G : M' →ₛₗ[(IsLocalization.map B σ h : S →+* B)] N') :
    G = mapSemilinear S B f g h F ↔ ∀ x, G (f x) = g (F x) := by
  refine ⟨by rintro rfl; exact mapSemilinear_apply S B f g h F, fun he ↦ ?_⟩
  ext a
  obtain ⟨⟨x, s⟩, rfl⟩ := mk'_surjective p f a
  change G (mk' f x s) = _
  rw [Function.uncurry_apply_pair, mapSemilinear_mk', eq_comm, mk'_eq_iff,
    ← he, ← mk'_cancel' f x s, Submonoid.smul_def, Submonoid.smul_def,
    ← algebraMap_smul S, map_smulₛₗ, IsLocalization.map_eq, algebraMap_smul]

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
theorem existsUnique_bijective_semilinear (hpq : p.map σ = q)
    (hf : Function.Bijective F) {τ : S →+* B}
    (ht : ∀ a, τ (algebraMap R S a) = algebraMap A B (σ a)) :
    ∃! G : M' →ₛₗ[τ] N', Function.Bijective G ∧ ∀ x, g (F x) = G (f x) := by
  have hm := Submonoid.map_le_iff_le_comap.mp hpq.le
  have hs (t) (ht : t ∈ q) : ∃ r ∈ p, t ∣ σ r := by
    obtain ⟨r, hr, rfl⟩ := hpq.ge ht
    exact ⟨r, hr, dvd_refl _⟩
  rw [← IsLocalization.map_unique hm τ ht]
  exact ⟨mapSemilinear S B f g hm F, ⟨⟨mapSemilinear_injective S B f g hm F hs hf.1,
    mapSemilinear_surjective S B f g hm F hs hf.2⟩,
    fun x ↦ (mapSemilinear_apply S B f g hm F x).symm⟩,
    fun G hG ↦ (eq_mapSemilinear_iff S B f g hm F G).mpr fun x ↦ (hG.2 x).symm⟩

end IsLocalizedModule
