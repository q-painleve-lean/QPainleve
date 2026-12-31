/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Family
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Equations for an fppf local condition from affine open charts -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]
    (Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop)

/-- If existence of a single fppf witness admits finitely many equations
on an affine neighbourhood of every point, the fppf local condition is
defined by a finitely generated ideal on the whole base. -/
theorem exists_fg_fppfLocally_iff_le_ker_of_isAffineOpen
    (hq : ∀ (T : Type u) [CommRing T] [Algebra R T]
      (B : Type u) [CommRing B] [Algebra T B] [Algebra R B] [IsScalarTower R T B], Q T → Q B)
    (hj : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let B := Γ(Spec (.of R), U)
      let : Algebra R B := (Spec.preimage hu.fromSpec).hom.toAlgebra
      ∃ J : Ideal B, J.FG ∧ J.CutsOutOn (HasFppfWitness Q)) :
    ∃ I : Ideal R, I.FG ∧ ∀ (T : Type u) [CommRing T] [Algebra R T],
      FppfLocally Q T ↔ I ≤ RingHom.ker (algebraMap R T) := by
  choose U hx hu hJ using hj
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (U x : Set (Spec (.of R)))) (fun x ↦ (U x).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let A (i : s) : Type u := Γ(Spec (.of R), U i)
  let f (i : s) := Spec.preimage (hu i).fromSpec
  let (i : s) : Algebra R (A i) := (f i).hom.toAlgebra
  have hf (i : s) : Spec.map (f i) = (hu i).fromSpec := Spec.map_preimage _
  have (i : s) : Module.Flat R (A i) := by
    change (f i).hom.Flat
    rw [← Flat.SpecMap_iff, hf]
    infer_instance
  have (i : s) : Algebra.FinitePresentation R (A i) := by
    change (f i).hom.FinitePresentation
    rw [← LocallyOfFinitePresentation.SpecMap_iff, hf]
    infer_instance
  choose J hfg hj' using fun i : s ↦ hJ i
  suffices hc : ∀ x : PrimeSpectrum R,
      ∃ i : s, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A i))) by
    obtain ⟨I, _, hfi, hi⟩ := exists_ideal_fppfLocally_iff_le_ker (A := A) Q hc hq hj'
    exact ⟨I, hfi.mpr hfg, hi⟩
  intro x
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  refine ⟨⟨i, hi⟩, ?_⟩
  change x ∈ Set.range (Spec.map (f ⟨i, hi⟩))
  rw [hf, (hu i).range_fromSpec]
  exact hxi

end TauCeti.FunctorOfPoints
