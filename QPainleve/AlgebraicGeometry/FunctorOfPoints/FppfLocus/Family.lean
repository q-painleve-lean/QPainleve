/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Basic
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Equations
import Mathlib.RingTheory.FiniteStability
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-! # Gluing equations over a finite fppf family -/

public section

open scoped TensorProduct

universe u

open TauCeti.FunctorOfPoints

/-- Equations for existence of one fppf witness also characterize pointwise
fppf solvability, since vanishing descends along a covering family. -/
theorem Ideal.CutsOutOn.fppfLocally {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop} {J : Ideal A}
    (h : J.CutsOutOn (HasFppfWitness Q)) : J.CutsOutOn (FppfLocally Q) := by
  apply Ideal.CutsOutOn.of_isScalarTower
  intro T _ _ _ _
  let f := IsScalarTower.toAlgHom R A T
  exact ⟨le_ker_of_fppfLocally Q (fun _ _ _ g hg ↦
    (h.iff_le_ker g).mp (HasFppfWitness.of Q hg)) f,
    fun ht ↦ ((h.iff_le_ker f).mpr ht).fppfLocally Q⟩

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]
    (Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop)
    {ι : Type*} {A : ι → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Module.Flat R (A i)] [∀ i, Algebra.FinitePresentation R (A i)]

/-- Local solutions after base change to the members of any fppf covering
family suffice for local solvability over the original test algebra. -/
theorem fppfLocally_of_forall_tensorProduct
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A i))))
    (T : Type u) [CommRing T] [Algebra R T]
    (h : ∀ i, FppfLocally Q (T ⊗[R] A i)) : FppfLocally Q T := by
  rw [fppfLocally_iff]
  intro x
  obtain ⟨i, hi⟩ := hc (PrimeSpectrum.comap (algebraMap R T) x)
  let C := T ⊗[R] A i
  obtain ⟨y, hy⟩ : x ∈ Set.range (PrimeSpectrum.comap (algebraMap T C)) := by
    rw [PrimeSpectrum.range_comap_algebraMap_tensorProduct]
    exact hi
  obtain ⟨B, _, _, _, _, hf, hfp, ⟨z, hz⟩, hB⟩ := (fppfLocally_iff Q C).mp (h i) y
  let : Algebra T B := ((algebraMap C B).comp (algebraMap T C)).toAlgebra
  have : IsScalarTower T C B := .of_algebraMap_eq' rfl
  have : IsScalarTower R T B := .to₁₂₄ R T C B
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Flat.trans T C B, Algebra.FinitePresentation.trans T C B, ?_, hB⟩
  exact ⟨z, (PrimeSpectrum.comap_comp_apply (algebraMap T C) (algebraMap C B) z).trans
    ((congrArg (PrimeSpectrum.comap (algebraMap T C)) hz).trans hy)⟩

/-- Suppose a condition is stable under scalar extension. On each member of
a finite fppf covering family, assume that fppf local solvability
is cut out by an ideal. Then the same condition is defined over the
base by an ideal with precisely those extensions. Finite generation descends
alongside the equations. -/
theorem exists_ideal_fppfLocally_iff_le_ker [Finite ι]
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A i))))
    (hq : ∀ (T : Type u) [CommRing T] [Algebra R T]
      (B : Type u) [CommRing B] [Algebra T B] [Algebra R B] [IsScalarTower R T B], Q T → Q B)
    {J : ∀ i, Ideal (A i)} (hJ : ∀ i, (J i).CutsOutOn (FppfLocally Q)) :
    ∃ I : Ideal R, (∀ i, I.map (algebraMap R (A i)) = J i) ∧
      (I.FG ↔ ∀ i, (J i).FG) ∧ ∀ (T : Type u) [CommRing T] [Algebra R T],
        FppfLocally Q T ↔ I ≤ RingHom.ker (algebraMap R T) := by
  have : Module.FaithfullyFlat R (∀ i, A i) := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff]
    change (RingHom.pi fun i ↦ algebraMap R (A i)).FaithfullyFlat
    exact (TauCeti.faithfullyFlat_pi_iff _).mpr
      ⟨fun i ↦ RingHom.flat_algebraMap_iff.mpr inferInstance, hc⟩
  obtain ⟨I, hm, hfi, hi⟩ := Ideal.CutsOutOn.exists_ideal_le_ker_iff_forall_tensorProduct hJ
  refine ⟨I, hm, hfi, fun T _ _ ↦ ⟨?_, fun ht ↦
    fppfLocally_of_forall_tensorProduct Q hc T ((hi T).mp ht)⟩⟩
  apply le_ker_of_fppfLocally Q (I := I) _ (Algebra.ofId R T)
  intro B _ _ g hb
  rw [show g.toRingHom = algebraMap R B from RingHom.ext fun r ↦ g.commutes r]
  exact (hi B).mpr fun i ↦
    (HasFppfWitness.of Q (hq B (B ⊗[R] A i) hb)).fppfLocally Q

end TauCeti.FunctorOfPoints
