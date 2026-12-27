/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.Center.Alignment
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Fiber
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Data.DFinsupp.Small

/-!
# Free covers for translating toric centers

A character of a subgroup extends after pulling back the ambient group algebra
along evaluation at the character. The coset basis survives this base change
even when the index is not invertible. Applying this construction to the ratio
of two center characters gives the cover on which their translation exists.
-/

public noncomputable section

open Multiplicative TauCeti.DiagonalizableGroup

universe u v w

namespace QPainleve.CharacterTorus

variable {R : Type u} [CommRing R] {A : Type w} {N : Type v} [AddGroup A] [AddCommGroup N]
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
  let H := v.range.toSubgroup
  let S := MonoidAlgebra R (Multiplicative N) ⧸ fiberIdeal H.subtype χ
  let b := (basisQuotientFiberIdeal χ H.subtype_injective).reindex
    (Subgroup.quotientEquivOfEq H.range_subtype)
  obtain ⟨z, hz⟩ := fiberPointsEquiv H.subtype χ S (AlgHom.id R S)
  refine ⟨S, inferInstance, inferInstance, ⟨b⟩, z, ?_⟩
  apply MonoidHom.ext
  intro a
  change Units.map (algebraMap R S) (c₁ a) * z (ofAdd (v a.toAdd)) =
    Units.map (algebraMap R S) (c₂ a)
  have he : z (ofAdd (v a.toAdd)) = Units.map (algebraMap R S) (c₂ a / c₁ a) :=
    (hz (ofAdd (v.rangeRestrict a.toAdd))).trans (congrArg _ (hχ a.toAdd))
  rw [he, ← map_mul, mul_div_cancel]

/-- When the quotient lattice is small, a translating cover with its full coset
basis exists in the same universe as the coefficient ring. -/
theorem exists_center_translation_of_small [Small.{u} (N ⧸ v.range)]
    (h : ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Nonempty (Module.Basis (N ⧸ v.range) R S) ∧
      ∃ z : Multiplicative N →* Sˣ,
        (Units.map (algebraMap R S).toMonoidHom).comp c₁ * z.comp v.toMultiplicative =
        (Units.map (algebraMap R S).toMonoidHom).comp c₂ := by
  obtain ⟨S, _, _, ⟨b⟩, hz⟩ := exists_center_translation_with_basis v c₁ c₂ h
  have : Small.{u} S := small_map b.repr.toEquiv
  let e : S ≃ₐ[R] Shrink.{u} S := (Shrink.algEquiv R S).symm
  let b' := b.map e.toLinearEquiv
  obtain ⟨z, hz⟩ := hz
  refine ⟨Shrink.{u} S, inferInstance, inferInstance, ⟨b'⟩,
    (Units.map e.toAlgHom.toMonoidHom).comp z, ?_⟩
  apply MonoidHom.ext
  intro x
  apply Units.ext
  simpa using congrArg e (congrArg Units.val (DFunLike.congr_fun hz x))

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
    obtain ⟨S, _, _, ⟨b⟩, hz⟩ := exists_center_translation_of_small v c₁ c₂ h
    have := Module.Finite.of_basis b
    have := Module.Free.of_basis b
    have := Module.finitePresentation_of_projective R S
    exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance,
      Module.FaithfullyFlat.of_linearEquiv _ _ b.repr, inferInstance, ⟨b⟩, hz⟩

end QPainleve.CharacterTorus
