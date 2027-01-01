/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.AffineOpen.Spec
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Family

/-! # Equations for an fppf local condition from affine open charts -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]
    (Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop)

/-- If fppf local solvability admits finitely many equations
on an affine neighbourhood of every point, the fppf local condition is
defined by a finitely generated ideal on the whole base. -/
theorem exists_fg_fppfLocally_iff_le_ker_of_isAffineOpen
    (hq : ∀ (T : Type u) [CommRing T] [Algebra R T]
      (B : Type u) [CommRing B] [Algebra T B] [Algebra R B] [IsScalarTower R T B], Q T → Q B)
    (hj : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let B := Γ(Spec (.of R), U)
      let : Algebra R B := (Spec.preimage hu.fromSpec).hom.toAlgebra
      ∃ J : Ideal B, J.FG ∧ J.CutsOutOn (FppfLocally Q)) :
    ∃ I : Ideal R, I.FG ∧ ∀ (T : Type u) [CommRing T] [Algebra R T],
      FppfLocally Q T ↔ I ≤ RingHom.ker (algebraMap R T) := by
  choose U hx hu hJ using hj
  let A (i : PrimeSpectrum R) : Type u := Γ(Spec (.of R), U i)
  let (i : PrimeSpectrum R) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
  obtain ⟨hflat, hfp, hc⟩ :=
    flat_finitePresentation_forall_exists_mem_range hu (fun x ↦ ⟨x, hx x⟩)
  have (i : PrimeSpectrum R) : Module.Flat R (A i) := hflat i
  have (i : PrimeSpectrum R) : Algebra.FinitePresentation R (A i) := hfp i
  choose J hfg hj' using hJ
  obtain ⟨I, _, hfi, hi⟩ := exists_ideal_fppfLocally_iff_le_ker
    (A := A) Q hc hq hj'
  exact ⟨I, hfi.mpr hfg, hi⟩

end TauCeti.FunctorOfPoints
