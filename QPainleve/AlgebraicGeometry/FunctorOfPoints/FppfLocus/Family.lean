/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Basic
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Equations
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-! # Gluing equations over a finite fppf family -/

public section

open scoped TensorProduct

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]
    (Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop)
    {ι : Type*} {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Module.Flat R (A i)] [∀ i, Algebra.FinitePresentation R (A i)]

/-- Compose a covering family with a single fppf witness on each member
after base change. The original family need not be finite. -/
theorem fppfLocally_of_forall_hasFppfWitness
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A i))))
    (T : Type u) [CommRing T] [Algebra R T]
    (h : ∀ i, HasFppfWitness Q (T ⊗[R] A i)) : FppfLocally Q T := by
  rw [fppfLocally_iff]
  intro x
  obtain ⟨i, hi⟩ := hc (PrimeSpectrum.comap (algebraMap R T) x)
  let C := T ⊗[R] A i
  obtain ⟨y, hy⟩ : x ∈ Set.range (PrimeSpectrum.comap (algebraMap T C)) := by
    rw [PrimeSpectrum.range_comap_algebraMap_tensorProduct]
    exact hi
  obtain ⟨B, _, _, _, _, hf, hfp, hB⟩ := (hasFppfWitness_iff Q _).mp (h i)
  let : Algebra T B := ((algebraMap C B).comp (algebraMap T C)).toAlgebra
  have : IsScalarTower T C B := .of_algebraMap_eq' rfl
  have : IsScalarTower R T B := .to₁₂₄ R T C B
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Flat.trans T C B, Algebra.FinitePresentation.trans T C B, ?_, hB⟩
  obtain ⟨z, hz⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
    (RingHom.faithfullyFlat_algebraMap_iff.mpr hf)).2 y
  exact ⟨z, (PrimeSpectrum.comap_comp_apply (algebraMap T C) (algebraMap C B) z).trans
    ((congrArg (PrimeSpectrum.comap (algebraMap T C)) hz).trans hy)⟩

/-- Suppose a condition is stable under scalar extension. On each member of
a finite fppf covering family, assume that existence of a single fppf witness
is cut out by an ideal. Then the fppf local condition is defined over the
base by an ideal with precisely those extensions. Finite generation descends
alongside the equations. -/
theorem exists_ideal_fppfLocally_iff_le_ker [Finite ι]
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A i))))
    (hq : ∀ (T : Type u) [CommRing T] [Algebra R T]
      (B : Type u) [CommRing B] [Algebra T B] [Algebra R B] [IsScalarTower R T B], Q T → Q B)
    {J : ∀ i, Ideal (A i)} (hJ : ∀ i, (J i).CutsOutOn (HasFppfWitness Q)) :
    ∃ I : Ideal R, (∀ i, I.map (algebraMap R (A i)) = J i) ∧
      (I.FG ↔ ∀ i, (J i).FG) ∧ ∀ (T : Type u) [CommRing T] [Algebra R T],
        FppfLocally Q T ↔ I ≤ RingHom.ker (algebraMap R T) := by
  have : Module.FaithfullyFlat R (∀ i, A i) := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff]
    change (RingHom.pi fun i ↦ algebraMap R (A i)).FaithfullyFlat
    exact (TauCeti.faithfullyFlat_pi_iff _).mpr
      ⟨fun i ↦ RingHom.flat_algebraMap_iff.mpr inferInstance, hc⟩
  obtain ⟨I, hm, hfi, hi⟩ := Ideal.CutsOutOn.exists_ideal_forall_tensorProduct hJ
  have h (T : Type u) [CommRing T] [Algebra R T] (ht : Q T) :
      I ≤ RingHom.ker (algebraMap R T) := by
    refine (hi T).mpr fun i ↦ ?_
    let C := T ⊗[R] A i
    rw [hasFppfWitness_iff]
    exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hq T C ht⟩
  have he (T : Type u) [CommRing T] [Algebra R T] :
      FppfLocally Q T ↔ I ≤ RingHom.ker (algebraMap R T) :=
    ⟨le_ker_of_fppfLocally Q h T,
      fun ht ↦ fppfLocally_of_forall_hasFppfWitness Q hc T ((hi T).mp ht)⟩
  exact ⟨I, hm, hfi, he⟩

end TauCeti.FunctorOfPoints
