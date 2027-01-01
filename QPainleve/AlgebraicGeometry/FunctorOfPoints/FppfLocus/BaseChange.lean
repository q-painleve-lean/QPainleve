/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Basic
public import QPainleve.RingTheory.Spectrum.Prime.Geometric.Point

/-! # Changing the coefficient ring of a local condition -/

public section

universe u

namespace TauCeti.FunctorOfPoints

variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    {P : ∀ (T : Type u) [CommRing T] [Algebra A T], Prop}
    {Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop}

/-- Equivalent tests on all towers over an intermediate coefficient ring give
equivalent local conditions on its algebras. Neither test needs to be a sheaf. -/
theorem fppfLocally_iff_of_tower
    (he : ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B],
      P B ↔ Q B) :
    FppfLocally P S ↔ FppfLocally Q S := by
  rw [fppfLocally_iff, fppfLocally_iff]
  apply forall_congr'
  intro x
  constructor
  · rintro ⟨B, _, _, _, _, hfl, hfp, hx, hi⟩
    let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
    have : IsScalarTower R A B := .of_algebraMap_eq' rfl
    have : IsScalarTower R S B := .to₁₃₄ R A S B
    exact ⟨B, _, _, _, inferInstance, hfl, hfp, hx, (he B).mp hi⟩
  · rintro ⟨B, _, _, _, _, hfl, hfp, hx, hi⟩
    let : Algebra A B := ((algebraMap S B).comp (algebraMap A S)).toAlgebra
    have : IsScalarTower A S B := .of_algebraMap_eq' rfl
    have : IsScalarTower R A B := .to₁₂₄ R A S B
    exact ⟨B, _, _, _, inferInstance, hfl, hfp, hx, (he B).mpr hi⟩

/-- Every geometric point of the test algebra lifts to an fppf witness,
with compatible algebra structures over both coefficient rings. -/
theorem FppfLocally.exists_lift (h : FppfLocally Q S) (K : Type u)
    [Field K] [IsAlgClosed K] [Algebra S K] [Algebra R K] [IsScalarTower R S K] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra S B) (_ : Algebra R B) (_ : IsScalarTower R S B)
      (_ : Algebra B K) (_ : IsScalarTower S B K) (_ : IsScalarTower R B K),
      Module.Flat S B ∧ Algebra.FinitePresentation S B ∧ Q B := by
  obtain ⟨B, _, _, _, _, hfl, hfp, hx, hB⟩ :=
    (fppfLocally_iff Q S).mp h (PrimeSpectrum.comap (algebraMap S K) ⊥)
  obtain ⟨f⟩ := PrimeSpectrum.nonempty_algHom_iff_mem_range_comap.mpr hx
  let : Algebra B K := f.toRingHom.toAlgebra
  have : IsScalarTower S B K := .of_algHom f
  have : IsScalarTower R B K := .to₁₃₄ R S B K
  exact ⟨B, _, _, _, inferInstance, _, inferInstance, inferInstance, hfl, hfp, hB⟩

end TauCeti.FunctorOfPoints
