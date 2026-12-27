/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.Center.Period
public import QPainleve.Geometry.Toric.CharacterTorus.TorusLocalization

/-!
# Affine descent along the admissible period map

The signed inverse period map on marked centers admits a section once the ray
span is torsion-free. When the span has finite index, maps from the admissible
center locus to any affine target descend uniquely to the period locus exactly
when they are invariant under translations on test algebras. For the descent
direction we compare the universal tuple with the section after a finite free
faithfully flat extension. This includes indices divisible by the characteristic.
-/

public noncomputable section

open TauCeti TauCeti.SplitTorus Multiplicative

namespace QPainleve.CharacterTorus.Period

universe u v w
variable (k : Type u) [CommRing k] {N : Type v} [AddCommGroup N]
    {ι : Type w} [Fintype ι] (v : ι → N)
    (d : LinearMap.ker (Fintype.linearCombination ℤ v))
    (roots : Set (LinearMap.ker (Fintype.linearCombination ℤ v)))

local notation "V" => Fintype.linearCombination ℤ v
local notation "P" => PeriodRing k d roots
local notation "C" => CenterRing k v d roots

variable {A : Type*} [CommRing A] [Algebra k A]

/-- Pull an admissible period function back to the marked center torus. -/
def periodPullback : P →ₐ[k] C :=
  let c := centerPointsEquiv k v d roots (AlgHom.id k C)
  (periodPointsEquiv k d roots).symm ⟨periodMap v c.val, c.property⟩

/-- Composition transports an admissible period by applying the coefficient map. -/
theorem periodPointsEquiv_comp {R : Type*} [CommRing R] [Algebra k R]
    (g : A →ₐ[k] R) (f : P →ₐ[k] A) :
    (periodPointsEquiv k d roots (g.comp f)).val =
      (Units.map g.toMonoidHom).comp (periodPointsEquiv k d roots f).val := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  obtain ⟨x, rfl⟩ := ofAdd.surjective x
  rw [val_periodPointsEquiv, MonoidHom.comp_apply, Units.coe_map, val_periodPointsEquiv]
  rfl

/-- The pullback carries a tuple of centers to its signed inverse period character. -/
@[simp] theorem periodPointsEquiv_comp_periodPullback (f : C →ₐ[k] A) :
    (periodPointsEquiv k d roots (f.comp (periodPullback k v d roots))).val =
      periodMap v (centerPointsEquiv k v d roots f).val := by
  rw [periodPointsEquiv_comp, periodPullback, Equiv.apply_symm_apply]
  let c := centerPointsEquiv k v d roots (AlgHom.id k C)
  have hs : (centerPointsEquiv k v d roots f).val =
      fun i ↦ Units.map f.toMonoidHom (c.val i) := by
    funext j
    apply Units.ext
    simp [c]
  rw [hs]
  exact (periodMap_map v _ f.toRingHom).symm

/-- Two admissible tuples lie over the same base point exactly when their periods agree. -/
theorem comp_periodPullback_eq_iff (x y : C →ₐ[k] A) :
    x.comp (periodPullback k v d roots) = y.comp (periodPullback k v d roots) ↔
      periodMap v (centerPointsEquiv k v d roots x).val =
        periodMap v (centerPointsEquiv k v d roots y).val := by
  rw [← (periodPointsEquiv k d roots).injective.eq_iff, Subtype.ext_iff,
    periodPointsEquiv_comp_periodPullback, periodPointsEquiv_comp_periodPullback]

/-- Every admissible period has a lift to centers, functorially in the test algebra. -/
theorem exists_section_periodPullback [Module.IsTorsionFree ℤ (V).range] :
    ∃ σ : C →ₐ[k] P, σ.comp (periodPullback k v d roots) = AlgHom.id k P := by
  let a := periodPointsEquiv k d roots (AlgHom.id k P)
  obtain ⟨s, hs⟩ := periodMap_surjective v a.val
  let c : {t : ι → Pˣ // Admissible d roots (periodMap v t)} :=
    ⟨s, by rw [hs]; exact a.property⟩
  refine ⟨(centerPointsEquiv k v d roots).symm c, ?_⟩
  apply (periodPointsEquiv k d roots).injective
  apply Subtype.ext
  rw [periodPointsEquiv_comp_periodPullback, Equiv.apply_symm_apply]
  exact hs

private theorem periodMap_eq_of_translate (s t : ι → Aˣ)
    (γ : Multiplicative N →* Aˣ)
    (h : ∀ i, s i * γ (ofAdd (v i)) = t i) : periodMap v s = periodMap v t := by
  classical
  rw [periodMap_eq_iff]
  apply periods_eq_of_center_translation _ _ _ (MonoidHom.id Aˣ) Function.injective_id γ
  rw [eq_translation_iff]
  simpa using h

/-- The admissible period torus is the quotient of the admissible center torus by
translations for affine targets. It suffices to test invariance on algebras in
the universe of the two coordinate rings. -/
theorem existsUnique_factor_iff_translationInvariant
    [Module.IsTorsionFree ℤ (V).range] [Finite (N ⧸ (V).range)]
    {D : Type*} [CommRing D] [Algebra k D] (f : D →ₐ[k] C) :
    (∃! g : D →ₐ[k] P, (periodPullback k v d roots).comp g = f) ↔
      ∀ (R : Type (max w u)) [CommRing R] [Algebra k R]
        (x y : C →ₐ[k] R) (γ : Multiplicative N →* Rˣ),
        (∀ i, (centerPointsEquiv k v d roots x).val i * γ (ofAdd (v i)) =
          (centerPointsEquiv k v d roots y).val i) →
        x.comp f = y.comp f := by
  let p := periodPullback k v d roots
  constructor
  · rintro ⟨g, rfl, -⟩ R _ _ x y γ h
    have hxy : x.comp p = y.comp p := by
      rw [comp_periodPullback_eq_iff]
      exact periodMap_eq_of_translate v _ _ γ h
    rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hxy]
  · intro h
    obtain ⟨σ, hσ⟩ := exists_section_periodPullback k v d roots
    refine ⟨σ.comp f, ?_, ?_⟩
    · let φ := p.comp σ
      have hxy : φ.comp p = (AlgHom.id k C).comp p := by
        rw [show φ = p.comp σ from rfl, AlgHom.comp_assoc, hσ, AlgHom.comp_id, AlgHom.id_comp]
      rw [comp_periodPullback_eq_iff] at hxy
      obtain ⟨S, _, _, _, _, hflat, _, _, γ, hγ⟩ :=
        (exists_fppf_translation_iff_periodMap_eq v _ _).mpr hxy
      let : Algebra k S := ((algebraMap C S).comp (algebraMap k C)).toAlgebra
      let : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      let i := IsScalarTower.toAlgHom k C S
      have he := h S (i.comp φ) (i.comp (AlgHom.id k C)) γ (by
        simp only [centerPointsEquiv_apply] at hγ ⊢
        exact hγ)
      rw [AlgHom.comp_assoc i φ, AlgHom.comp_assoc i (AlgHom.id k C), AlgHom.id_comp] at he
      change p.comp (σ.comp f) = f
      rw [← AlgHom.comp_assoc]
      have hi : Function.Injective i := (RingHom.faithfullyFlat_algebraMap_iff.mpr hflat).injective
      exact (AlgHom.cancel_left hi).mp he
    · intro g hg
      rw [← hg, ← AlgHom.comp_assoc, hσ, AlgHom.id_comp]

end QPainleve.CharacterTorus.Period
