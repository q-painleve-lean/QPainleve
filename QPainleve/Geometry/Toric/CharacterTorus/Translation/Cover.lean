/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.Center.Alignment
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import QPainleve.Algebra.AlgebraicGroup.DiagonalizableGroup.Fiber
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.Finiteness.Small

/-!
# Finite free covers for translating toric centers

A character of a subgroup extends after pulling back the ambient group algebra
along evaluation at the character. The coset basis survives this base change
even when the index is not invertible. Applying this construction to the ratio
of two center characters gives the cover on which their translation exists.
-/

public noncomputable section

open Multiplicative TauCeti.DiagonalizableGroup

universe u v w

namespace QPainleve.CharacterTorus

variable {R : Type u} [CommRing R] {A : Type w} {N : Type v} [AddCommGroup A] [AddCommGroup N]
  (v : A →+ N) (c₁ c₂ : Multiplicative A →* Rˣ)

/-- Over any ring, equality of periods is sufficient for alignment over a free
algebra with a basis indexed by the quotient lattice. -/
theorem exists_center_translation_with_basis
    (h : ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a)) :
    ∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra R S),
      Nonempty (Module.Basis (N ⧸ v.range) R S) ∧
      ∃ z : Multiplicative N →* Sˣ,
        (Units.map (algebraMap R S).toMonoidHom).comp c₁ * z.comp v.toMultiplicative =
        (Units.map (algebraMap R S).toMonoidHom).comp c₂ := by
  obtain ⟨χ, hχ, _⟩ := exists_ratio_on_image v c₁ c₂ h
  obtain ⟨S, _, _, ⟨b⟩, z, hz⟩ := exists_extension_with_coset_basis v.range.toSubgroup χ
  refine ⟨S, inferInstance, inferInstance, ⟨b⟩, z, ?_⟩
  apply MonoidHom.ext
  intro a
  rw [_root_.mul_apply]
  apply mul_eq_of_eq_div'
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_div]
  exact (hz (ofAdd (v.rangeRestrict a.toAdd))).trans (congrArg _ (hχ a.toAdd))

/-- For a finite-index charge image the translating cover is finite free and fppf.
Its basis gives the degree even over rings of positive characteristic. -/
theorem exists_fppf_center_translation_iff [Finite (N ⧸ v.range)] :
    (∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Module.Finite R S ∧ Module.Free R S ∧ Module.FaithfullyFlat R S ∧
      Algebra.FinitePresentation R S ∧ Nonempty (Module.Basis (N ⧸ v.range) R S) ∧
      ∃ z : Multiplicative N →* Sˣ,
        (Units.map (algebraMap R S).toMonoidHom).comp c₁ * z.comp v.toMultiplicative =
        (Units.map (algebraMap R S).toMonoidHom).comp c₂) ↔
      ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a) := by
  constructor
  · rintro ⟨S, _, _, _, _, _, _, _, z, hz⟩
    apply periods_eq_of_center_translation v c₁ c₂ (Units.map (algebraMap R S).toMonoidHom) _ z hz
    exact Units.map_injective (RingHom.faithfullyFlat_algebraMap_iff.mpr
      (inferInstance : Module.FaithfullyFlat R S)).injective
  · intro h
    obtain ⟨S, _, _, ⟨b⟩, hz⟩ := exists_center_translation_with_basis v c₁ c₂ h
    have := Module.Finite.of_basis b
    have : Small.{u} S := Module.Finite.small R S
    let e : S ≃ₐ[R] Shrink.{u} S := (Shrink.algEquiv R S).symm
    let b' := b.map e.toLinearEquiv
    have := Module.Finite.of_basis b'
    have := Module.Free.of_basis b'
    have := Module.finitePresentation_of_projective R (Shrink.{u} S)
    obtain ⟨z, hz⟩ := hz
    refine ⟨Shrink.{u} S, inferInstance, inferInstance, inferInstance, inferInstance,
      Module.FaithfullyFlat.of_linearEquiv _ _ b'.repr, inferInstance, ⟨b'⟩,
      (Units.map e.toAlgHom.toMonoidHom).comp z, ?_⟩
    apply MonoidHom.ext
    intro x
    apply Units.ext
    simpa using congrArg e (congrArg Units.val (DFunLike.congr_fun hz x))

end QPainleve.CharacterTorus
