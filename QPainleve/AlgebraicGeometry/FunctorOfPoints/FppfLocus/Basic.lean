/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Basic
import TauCeti.RingTheory.Flat.Annihilator
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! # Conditions on algebras after fppf extension

A single faithfully flat algebra of finite presentation suffices for many
local criteria. A covering family allows a different algebra at each point.
Passing from the family to a single witness would require a gluing property
of the condition. Descent of vanishing needs no such hypothesis.
-/

public section

open scoped TensorProduct

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]
    (Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop)

/-- The condition holds over a single faithfully flat finitely presented algebra. -/
def HasFppfWitness (T : Type u) [CommRing T] [Algebra R T] : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra T B) (_ : Algebra R B)
    (_ : IsScalarTower R T B), Module.FaithfullyFlat T B ∧ Algebra.FinitePresentation T B ∧ Q B

/-- The condition holds after a flat finitely presented extension around
each point of the spectrum. -/
def FppfLocally (T : Type u) [CommRing T] [Algebra R T] : Prop :=
  ∀ x : PrimeSpectrum T,
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra T B) (_ : Algebra R B)
      (_ : IsScalarTower R T B), Module.Flat T B ∧ Algebra.FinitePresentation T B ∧
        x ∈ Set.range (PrimeSpectrum.comap (algebraMap T B)) ∧ Q B

/-- Unpack one faithfully flat witness, including the scalar tower. -/
theorem hasFppfWitness_iff (T : Type u) [CommRing T] [Algebra R T] :
    HasFppfWitness Q T ↔
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra T B) (_ : Algebra R B)
        (_ : IsScalarTower R T B), Module.FaithfullyFlat T B ∧ Algebra.FinitePresentation T B ∧
          Q B := Iff.rfl

/-- An fppf witness may be chosen separately over each prime. -/
theorem fppfLocally_iff (T : Type u) [CommRing T] [Algebra R T] :
    FppfLocally Q T ↔
      ∀ x : PrimeSpectrum T,
        ∃ (B : Type u) (_ : CommRing B) (_ : Algebra T B) (_ : Algebra R B)
          (_ : IsScalarTower R T B), Module.Flat T B ∧ Algebra.FinitePresentation T B ∧
            x ∈ Set.range (PrimeSpectrum.comap (algebraMap T B)) ∧ Q B := Iff.rfl

/-- A single faithfully flat witness covers every point. -/
theorem HasFppfWitness.fppfLocally {T : Type u} [CommRing T] [Algebra R T]
    (h : HasFppfWitness Q T) : FppfLocally Q T := by
  obtain ⟨B, _, _, _, _, hf, hp, hB⟩ := h
  have hs := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
    (RingHom.faithfullyFlat_algebraMap_iff.mpr hf)).2
  exact fun x ↦ ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hp, hs x, hB⟩

/-- Any equations necessary for the condition itself are necessary for its
fppf localization. The equations may be infinite in number. -/
theorem le_ker_of_fppfLocally {I : Ideal R}
    (h : ∀ (B : Type u) [CommRing B] [Algebra R B], Q B → I ≤ RingHom.ker (algebraMap R B))
    (T : Type u) [CommRing T] [Algebra R T] (hl : FppfLocally Q T) :
    I ≤ RingHom.ker (algebraMap R T) := by
  intro r hr
  rw [RingHom.mem_ker]
  apply TauCeti.eq_zero_of_forall_exists_flat_one_tmul_eq_zero.{u} (R := T)
  intro p hp
  obtain ⟨B, _, _, _, _, hf, _, hx, hB⟩ := hl ⟨p, hp.isPrime⟩
  refine ⟨B, inferInstance, inferInstance, hf, hx, ?_⟩
  apply (TensorProduct.rid T B).injective
  rw [map_zero, TensorProduct.rid_tmul, Algebra.smul_def, mul_one,
    ← IsScalarTower.algebraMap_apply]
  exact h B hB hr

end TauCeti.FunctorOfPoints
