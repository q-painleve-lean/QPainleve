/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.InvariantDegree
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.BaseChange

/-! # Local isomorphisms of projective-line difference connections -/

public noncomputable section

open TauCeti.FunctorOfPoints

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {R : Type u} [CommRing R] {I : (projectiveLine R).IdealSheafData}
    (q : Rˣ) (E F : RelativeDifferenceConnection (qShift R q).hom I)
    (A T : Type u) [CommRing A] [Algebra R A] [CommRing T] [Algebra A T] [Algebra R T]
    [IsScalarTower R A T]

local notation "qA" => Units.map (algebraMap R A : R →* A) q
local notation "IA" => Scheme.IdealSheafData.comap I (baseChangeProjection R A)
local notation "D(" S ")" => qShiftPullback q S I

/-- Existence of a horizontal isomorphism fppf locally over the test algebra.
The condition allows the isomorphism itself to vary among the witnesses. -/
def FppfLocallyIsomorphic (S : Type u) [CommRing S] [Algebra R S] : Prop :=
  FppfLocally (R := R) (fun B _ _ ↦ Nonempty (D(B).obj E ≅ D(B).obj F)) S

/-- The local isomorphism test as a condition on algebras. -/
theorem fppfLocallyIsomorphic_iff :
    FppfLocallyIsomorphic q E F A ↔
      FppfLocally (R := R) (fun B _ _ ↦ Nonempty (D(B).obj E ≅ D(B).obj F)) A := by
  rfl

/-- The local isomorphism test commutes with arbitrary coefficient changes. -/
@[simp] theorem fppfLocallyIsomorphic_qShiftPullback_iff :
    FppfLocallyIsomorphic qA (D(A).obj E) (D(A).obj F) T ↔
      FppfLocallyIsomorphic q E F T := by
  rw [fppfLocallyIsomorphic_iff, fppfLocallyIsomorphic_iff]
  exact fppfLocally_iff_of_tower fun B _ _ _ _ _ _ _ ↦
    nonempty_iso_qShiftPullback_qShiftPullback_iff q E F A B

variable {q E F A T}

/-- Over every geometric point of the test algebra there is an actual isomorphism. -/
theorem FppfLocallyIsomorphic.nonempty_iso_of_isAlgClosed
    (h : FppfLocallyIsomorphic q E F A) (K : Type u) [Field K] [IsAlgClosed K]
    [Algebra A K] [Algebra R K] [IsScalarTower R A K] :
    Nonempty (D(K).obj E ≅ D(K).obj F) := by
  rw [fppfLocallyIsomorphic_iff] at h
  obtain ⟨B, _, _, _, _, _, _, _, _, _, hB⟩ := h.exists_lift K
  exact nonempty_iso_qShiftPullback_of_tower q E F B K hB

/-- An isomorphism on the test algebra supplies a local witness. -/
theorem FppfLocallyIsomorphic.of_iso (i : D(A).obj E ≅ D(A).obj F) :
    FppfLocallyIsomorphic q E F A := by
  rw [fppfLocallyIsomorphic_iff]
  exact HasFppfWitness.fppfLocally _ (HasFppfWitness.of _ ⟨i⟩)

/-- Every connection is locally isomorphic to itself. -/
@[simp] theorem fppfLocallyIsomorphic_self (q : Rˣ)
    (E : RelativeDifferenceConnection (qShift R q).hom I) (A : Type u) [CommRing A] [Algebra R A] :
    FppfLocallyIsomorphic q E E A :=
  .of_iso (Iso.refl _)

/-- Invert the horizontal isomorphisms on each local witness. -/
@[symm] theorem FppfLocallyIsomorphic.symm (h : FppfLocallyIsomorphic q E F A) :
    FppfLocallyIsomorphic q F E A :=
  FppfLocally.mono h fun _ _ _ _ _ hi ↦ hi.map Iso.symm

/-- Compose horizontal isomorphisms on a common fppf refinement. -/
@[trans] theorem FppfLocallyIsomorphic.trans
    {G : RelativeDifferenceConnection (qShift R q).hom I}
    (h : FppfLocallyIsomorphic q E F A) (h' : FppfLocallyIsomorphic q F G A) :
    FppfLocallyIsomorphic q E G A := by
  rw [fppfLocallyIsomorphic_iff] at h h' ⊢
  apply (h.and h' (fun B _ _ C _ _ _ _ ↦ nonempty_iso_qShiftPullback_of_tower q E F B C)
    (fun B _ _ C _ _ _ _ ↦ nonempty_iso_qShiftPullback_of_tower q F G B C)).mono
  rintro B _ _ _ _ ⟨⟨i⟩, ⟨j⟩⟩
  exact ⟨i ≪≫ j⟩

/-- Local isomorphisms persist under further extension of the test algebra. -/
theorem FppfLocallyIsomorphic.of_tower (h : FppfLocallyIsomorphic q E F A)
    (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T] :
    FppfLocallyIsomorphic q E F T := by
  rw [fppfLocallyIsomorphic_iff] at h ⊢
  exact h.of_tower T fun B _ _ C _ _ _ _ ↦ nonempty_iso_qShiftPullback_of_tower q E F B C

/-- Over algebraically closed fields the local and actual isomorphism tests coincide. -/
@[simp] theorem fppfLocallyIsomorphic_iff_of_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] [Algebra R K] :
    FppfLocallyIsomorphic q E F K ↔ Nonempty (D(K).obj E ≅ D(K).obj F) :=
  ⟨fun h ↦ h.nonempty_iso_of_isAlgClosed K, fun ⟨i⟩ ↦ .of_iso i⟩

/-- The degree condition is invariant under local isomorphism. -/
theorem FppfLocallyIsomorphic.hasNonpositiveGeometricInvariantDegrees_iff
    (h : FppfLocallyIsomorphic q E F R) :
    HasNonpositiveGeometricInvariantDegrees q E ↔ HasNonpositiveGeometricInvariantDegrees q F :=
  hasNonpositiveGeometricInvariantDegrees_iff_of_fiberIso fun K _ _ _ ↦
    h.nonempty_iso_of_isAlgClosed K

/-- Local isomorphism over a test algebra identifies the two pulled-back degree tests. -/
theorem FppfLocallyIsomorphic.hasNonpositiveGeometricInvariantDegrees_qShiftPullback_iff
    (h : FppfLocallyIsomorphic q E F A) :
    HasNonpositiveGeometricInvariantDegrees qA (D(A).obj E) ↔
      HasNonpositiveGeometricInvariantDegrees qA (D(A).obj F) :=
  FppfLocallyIsomorphic.hasNonpositiveGeometricInvariantDegrees_iff
    ((fppfLocallyIsomorphic_qShiftPullback_iff q E F A A).mpr h)

/-- The geometric degree test itself is fppf local on every test algebra. -/
theorem fppfLocally_hasNonpositiveGeometricInvariantDegrees_iff :
    FppfLocally (R := R) (fun B _ _ ↦
      HasNonpositiveGeometricInvariantDegrees (q.map (algebraMap R B).toMonoidHom)
        (D(B).obj E)) A ↔
      HasNonpositiveGeometricInvariantDegrees qA (D(A).obj E) := by
  refine ⟨fun h ↦ ?_, fun h ↦ HasFppfWitness.fppfLocally _ (HasFppfWitness.of _ h)⟩
  rw [hasNonpositiveGeometricInvariantDegrees_iff]
  intro K _ _ _
  let : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := .of_algebraMap_eq' rfl
  apply (hasNonpositiveInvariantDegreesAt_qShiftPullback_iff q E A K).mpr
  obtain ⟨B, _, _, _, _, _, _, _, _, _, hB⟩ := h.exists_lift K
  exact (hasNonpositiveInvariantDegreesAt_qShiftPullback_iff q E B K).mp
    (hB.at K)

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
