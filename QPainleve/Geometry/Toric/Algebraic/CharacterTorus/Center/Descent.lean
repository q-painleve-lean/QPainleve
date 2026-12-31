/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Center.Period
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.TorusLocalization

/-!
# Affine descent along the admissible period map

The signed inverse period map on marked centers admits a section once the ray
span is torsion-free. Maps from the admissible center locus to any affine
target descend uniquely to the period locus exactly when they are
invariant under translations on test algebras. We compare the universal tuple
with the section after a faithfully flat extension with a basis indexed by the
quotient lattice. This also applies to spans of infinite index.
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

/-- The admissible period torus is the quotient of the admissible center torus by
translations for affine targets. It suffices to test invariance on algebras in
the universe of the two coordinate rings when the quotient by the ray span
is small in this universe. -/
theorem existsUnique_factor_iff_translationInvariant
    [Module.IsTorsionFree ℤ (V).range] [Small.{max w u} (N ⧸ (V).range)]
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
      have : Small.{max w u} (N ⧸ (V).toAddMonoidHom.range) :=
        inferInstanceAs (Small.{max w u} (N ⧸ (V).range))
      obtain ⟨S, _, _, ⟨b⟩, γ, hγ⟩ := exists_center_translation_of_small
        (V).toAddMonoidHom _ _ ((periodMap_eq_iff v _ _).mp hxy)
      have hflat : Module.FaithfullyFlat C S := .of_linearEquiv _ _ b.repr
      let : Algebra k S := ((algebraMap C S).comp (algebraMap k C)).toAlgebra
      let : IsScalarTower k C S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      let i := IsScalarTower.toAlgHom k C S
      have he := h S (i.comp φ) (i.comp (AlgHom.id k C)) γ (by
        classical
        simp only [centerPointsEquiv_apply] at hγ ⊢
        simpa using! (eq_translation_iff V _ _ (Units.map (algebraMap C S).toMonoidHom) γ).mp hγ)
      rw [AlgHom.comp_assoc i φ, AlgHom.comp_assoc i (AlgHom.id k C), AlgHom.id_comp] at he
      change p.comp (σ.comp f) = f
      rw [← AlgHom.comp_assoc]
      have hi : Function.Injective i := (RingHom.faithfullyFlat_algebraMap_iff.mpr hflat).injective
      exact (AlgHom.cancel_left hi).mp he
    · intro g hg
      rw [← hg, ← AlgHom.comp_assoc, hσ, AlgHom.id_comp]

end QPainleve.CharacterTorus.Period
