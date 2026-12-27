/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.CenterAlignment
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Finite free covers for translating toric centers

A character of a subgroup extends after pulling back the ambient group algebra
along evaluation at the character. The coset basis survives this base change
even when the index is not invertible. Applying this construction to the ratio
of two center characters gives the cover on which their translation exists.
-/

public noncomputable section

open Multiplicative TensorProduct MonoidAlgebra

universe u v w

namespace QPainleve.CharacterTorus

variable {R : Type u} [CommRing R] {G : Type v} [CommGroup G]

/-- Pulling back a map of diagonalizable groups along a point gives a free
extension algebra with one basis element per coset, carrying a lifted point. -/
theorem exists_extension_with_coset_basis (H : Subgroup G) (χ : H →* Rˣ) :
    ∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra R S),
      Nonempty (Module.Basis (G ⧸ H) R S) ∧
      ∃ z : G →* Sˣ, ∀ h : H, z h = Units.map (algebraMap R S) (χ h) := by
  let f := (MonoidAlgebra.lift ℤ R H (Units.coeHom R |>.comp χ)).toRingHom
  let g := mapDomainRingHom ℤ H.subtype
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let S := R ⊗[ℤ[H]] ℤ[G]
  let b : Module.Basis (G ⧸ H) ℤ[H] ℤ[G] :=
    (TauCeti.MonoidAlgebra.basisCosets ℤ H.subtype Subtype.val_injective).reindex
      (Equiv.cast (congrArg (fun K : Subgroup G ↦ G ⧸ K) H.range_subtype))
  let j : ℤ[G] →ₐ[ℤ[H]] S := Algebra.TensorProduct.includeRight
  refine ⟨S, inferInstance, inferInstance, ⟨b.baseChange R⟩,
    (j.toMonoidHom.comp (of ℤ G)).toHomUnits, ?_⟩
  intro h
  apply Units.ext
  change j (of ℤ G h.val) = algebraMap R S (χ h : R)
  have hg : g (of ℤ H h) = of ℤ G h.val := by simp [g, of_apply]
  have hf : f (of ℤ H h) = (χ h : R) := lift_of _ _
  rw [← hg, ← hf]
  change j (algebraMap ℤ[H] ℤ[G] _) = algebraMap R S (algebraMap ℤ[H] R _)
  rw [j.commutes, ← IsScalarTower.algebraMap_apply]

variable {A : Type w} {N : Type v} [AddCommGroup A] [AddCommGroup N]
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
  obtain ⟨χ, hχ⟩ := exists_ratio_on_image v c₁ c₂ h
  obtain ⟨S, _, _, ⟨b⟩, z, hz⟩ := exists_extension_with_coset_basis v.range.toSubgroup χ
  refine ⟨S, inferInstance, inferInstance, ⟨b⟩, z, ?_⟩
  apply MonoidHom.ext
  intro a
  rw [_root_.mul_apply]
  apply mul_eq_of_eq_div'
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_div]
  exact (hz (ofAdd (v.rangeRestrict a.toAdd))).trans (congrArg _ (hχ a.toAdd))

/-- A faithfully flat alignment already determines all the periods downstairs. -/
theorem periods_eq_of_center_translation {S : Type*} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (z : Multiplicative N →* Sˣ)
    (hz : (Units.map (algebraMap R S).toMonoidHom).comp c₁ * z.comp v.toMultiplicative =
      (Units.map (algebraMap R S).toMonoidHom).comp c₂) :
    ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a) := by
  intro a ha
  have hi := (RingHom.faithfullyFlat_algebraMap_iff.mpr
    (inferInstance : Module.FaithfullyFlat R S)).injective
  apply Units.map_injective (f := (algebraMap R S).toMonoidHom) hi
  simpa [AddMonoidHom.mem_ker.mp ha] using DFunLike.congr_fun hz (ofAdd a)

/-- For a finite-index charge image the translating cover is finite free and fppf.
Its basis gives the degree even over rings of positive characteristic. -/
theorem exists_fppf_center_translation_iff [Finite (N ⧸ v.range)] :
    (∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra R S),
      Module.Finite R S ∧ Module.Free R S ∧ Module.FaithfullyFlat R S ∧
      Algebra.FinitePresentation R S ∧ Nonempty (Module.Basis (N ⧸ v.range) R S) ∧
      ∃ z : Multiplicative N →* Sˣ,
        (Units.map (algebraMap R S).toMonoidHom).comp c₁ * z.comp v.toMultiplicative =
        (Units.map (algebraMap R S).toMonoidHom).comp c₂) ↔
      ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a) := by
  constructor
  · rintro ⟨S, _, _, _, _, _, _, _, z, hz⟩
    exact periods_eq_of_center_translation v c₁ c₂ z hz
  · intro h
    obtain ⟨S, _, _, ⟨b⟩, hz⟩ := exists_center_translation_with_basis v c₁ c₂ h
    have := Module.Finite.of_basis b
    have := Module.Free.of_basis b
    have := Module.finitePresentation_of_projective R S
    exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance,
      Module.FaithfullyFlat.of_linearEquiv _ _ b.repr, inferInstance, ⟨b⟩, hz⟩

end QPainleve.CharacterTorus
