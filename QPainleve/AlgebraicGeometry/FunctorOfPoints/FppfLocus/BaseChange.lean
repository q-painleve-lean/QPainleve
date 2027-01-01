/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Basic
public import QPainleve.RingTheory.Spectrum.Prime.Geometric.Point
import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Site

/-! # Changing the coefficient ring of a local condition -/

public section

universe u

namespace TauCeti.FunctorOfPoints

variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    {P : ∀ (T : Type u) [CommRing T] [Algebra A T], Prop}
    {Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop}

variable {Q' : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop}

/-- Pointwise implication preserves local solvability on the same witnesses. -/
theorem FppfLocally.mono (h : FppfLocally Q A)
    (imp : ∀ (B : Type u) [CommRing B] [Algebra R B], Q B → Q' B) : FppfLocally Q' A := by
  rw [fppfLocally_iff] at h ⊢
  intro x
  obtain ⟨B, _, _, _, _, hf, hp, hx, hB⟩ := h x
  exact ⟨B, _, _, _, inferInstance, hf, hp, hx, imp B hB⟩

open CategoryTheory Opposite

private def solutionSieve (A : CommAlgCat.{u} R)
    (stable : ∀ (B : Type u) [CommRing B] [Algebra R B] (C : Type u) [CommRing C]
      [Algebra B C] [Algebra R C] [IsScalarTower R B C], Q B → Q C) : Sieve (op A) where
  arrows := fun {B} _ ↦ Q B.unop
  downward_closed := by
    intro B C f h g
    let : Algebra B.unop C.unop := g.unop.hom.toRingHom.toAlgebra
    have : IsScalarTower R B.unop C.unop := IsScalarTower.of_algHom g.unop.hom
    exact stable B.unop C.unop h

/-- A condition preserved by extension remains locally solvable after any base change. -/
theorem FppfLocally.of_tower (h : FppfLocally Q A) (S : Type u)
    [CommRing S] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    (stable : ∀ (B : Type u) [CommRing B] [Algebra R B] (C : Type u) [CommRing C]
      [Algebra B C] [Algebra R C] [IsScalarTower R B C], Q B → Q C) : FppfLocally Q S := by
  let f := CommAlgCat.ofHom (IsScalarTower.toAlgHom R A S)
  let U := solutionSieve (CommAlgCat.of R A) stable
  apply (TauCeti.CommAlgCat.mem_fppfTopologyAlgebraic_iff_fppfLocally
    (Q := Q) (S := U.pullback f.op) (fun _ _ ↦ Iff.rfl)).mp
  exact (TauCeti.CommAlgCat.fppfTopologyAlgebraic R).pullback_stable _ <|
    (TauCeti.CommAlgCat.mem_fppfTopologyAlgebraic_iff_fppfLocally
      (Q := Q) (S := U) (fun _ _ ↦ Iff.rfl)).mpr h

/-- Two local conditions preserved by extension admit common local witnesses. -/
theorem FppfLocally.and (h : FppfLocally Q A) (h' : FppfLocally Q' A)
    (stable : ∀ (B : Type u) [CommRing B] [Algebra R B] (C : Type u) [CommRing C]
      [Algebra B C] [Algebra R C] [IsScalarTower R B C], Q B → Q C)
    (stable' : ∀ (B : Type u) [CommRing B] [Algebra R B] (C : Type u) [CommRing C]
      [Algebra B C] [Algebra R C] [IsScalarTower R B C], Q' B → Q' C) :
    FppfLocally (R := R) (fun B _ _ ↦ Q B ∧ Q' B) A := by
  let U := solutionSieve (CommAlgCat.of R A) stable
  let V := solutionSieve (CommAlgCat.of R A) stable'
  apply (TauCeti.CommAlgCat.mem_fppfTopologyAlgebraic_iff_fppfLocally
    (Q := fun B _ _ ↦ Q B ∧ Q' B) (S := U ⊓ V) (fun _ _ ↦ Iff.rfl)).mp
  rw [GrothendieckTopology.intersection_covering_iff]
  exact ⟨(TauCeti.CommAlgCat.mem_fppfTopologyAlgebraic_iff_fppfLocally
    (Q := Q) (S := U) (fun _ _ ↦ Iff.rfl)).mpr h,
    (TauCeti.CommAlgCat.mem_fppfTopologyAlgebraic_iff_fppfLocally
      (Q := Q') (S := V) (fun _ _ ↦ Iff.rfl)).mpr h'⟩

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
theorem FppfLocally.exists_lift (h : FppfLocally Q S) (K : Type*)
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
