/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.BaseChange
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.InvariantDegree
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular
public import QPainleve.RingTheory.Spectrum.Prime.Geometric.Point
import TauCeti.Algebra.Algebra.Hom

/-! # The invariant degree condition on geometric fibers -/

public noncomputable section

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
local notation "qK(" K ")" => Units.map (RingHom.toMonoidHom (algebraMap R K)) q
local notation "IK(" K ")" => Scheme.IdealSheafData.comap I (baseChangeProjection R K)
local notation "dim(" K ")" =>
  le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine K) K)

/-- On the line over a field the pole complement must be nonempty and every proper
nonzero invariant generic subspace must have saturation of nonpositive degree. -/
def HasNonpositiveInvariantDegreesAt (K : Type u) [Field K] [Algebra R K] : Prop :=
  ∃ _ : Nonempty IK(K).support.compl,
    ((toRational (qShift K qK(K)) IK(K)).obj (D(K).obj E)).HasNonpositiveInvariantDegrees
      K dim(K)

/-- Test the degree bound at every geometric point of the coefficient ring.
This includes the requirement that the rational connection exist on every such fiber. -/
def HasNonpositiveGeometricInvariantDegrees : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], HasNonpositiveInvariantDegreesAt q E K

/-- Unpack the geometric degree test as a family of field-valued tests. -/
theorem hasNonpositiveGeometricInvariantDegrees_iff :
    HasNonpositiveGeometricInvariantDegrees q E ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
        HasNonpositiveInvariantDegreesAt q E K :=
  Iff.rfl

variable {q E F}

/-- Specialize the geometric degree condition to any algebraically closed field. -/
theorem HasNonpositiveGeometricInvariantDegrees.at (h : HasNonpositiveGeometricInvariantDegrees q E)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] : HasNonpositiveInvariantDegreesAt q E K :=
  h K

/-- The degree test requires a rational connection, hence a nonempty pole complement. -/
theorem HasNonpositiveInvariantDegreesAt.nonempty {K : Type u} [Field K] [Algebra R K]
    (h : HasNonpositiveInvariantDegreesAt q E K) : Nonempty IK(K).support.compl :=
  h.choose

/-- On a nonempty pole complement this is precisely the rational invariant degree test. -/
theorem hasNonpositiveInvariantDegreesAt_iff (K : Type u) [Field K] [Algebra R K]
    [h : Nonempty IK(K).support.compl] :
    HasNonpositiveInvariantDegreesAt q E K ↔
      ((toRational (qShift K qK(K)) IK(K)).obj (D(K).obj E)).HasNonpositiveInvariantDegrees
        K dim(K) :=
  ⟨fun hK ↦ hK.choose_spec, fun hK ↦ ⟨h, hK⟩⟩

/-- Extract the degree bound on the rational connection at a geometric point. -/
theorem HasNonpositiveGeometricInvariantDegrees.toRational
    (h : HasNonpositiveGeometricInvariantDegrees q E)
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Nonempty IK(K).support.compl] :
    ((toRational (qShift K qK(K)) IK(K)).obj (D(K).obj E)).HasNonpositiveInvariantDegrees
      K dim(K) :=
  (h K).choose_spec

/-- A horizontal isomorphism on the given fiber suffices to transport the bound. -/
theorem hasNonpositiveInvariantDegreesAt_iff_of_iso
    {K : Type u} [Field K] [Algebra R K] (i : D(K).obj E ≅ D(K).obj F) :
    HasNonpositiveInvariantDegreesAt q E K ↔ HasNonpositiveInvariantDegreesAt q F K := by
  apply exists_congr
  intro h
  exact RationalDifferenceConnection.hasNonpositiveInvariantDegrees_iff_of_iso K dim(K)
    ((toRational (qShift K qK(K)) IK(K)).mapIso i)

variable (q E)

/-- Taking a field-valued point after arbitrary base change tests the same degree
condition as taking its composite with the base change. -/
@[simp] theorem hasNonpositiveInvariantDegreesAt_qShiftPullback_iff (K : Type u)
    [Field K] [Algebra A K] [Algebra R K] [IsScalarTower R A K] :
    HasNonpositiveInvariantDegreesAt qA (D(A).obj E) K ↔
      HasNonpositiveInvariantDegreesAt q E K := by
  have hn : Nonempty ((IA).comap (baseChangeProjection A K)).support.compl ↔
      Nonempty IK(K).support.compl := by
    rw [← Scheme.IdealSheafData.comap_comp, baseChangeProjection_comp_baseChangeProjection]
  rw [HasNonpositiveInvariantDegreesAt, HasNonpositiveInvariantDegreesAt,
    exists_prop_congr_dom (propext hn)]
  apply exists_congr
  intro h
  have := hn.mpr h
  simp only [qShiftPullback_def]
  exact hasNonpositiveInvariantDegrees_pullback_pullback_iff _ _
    (baseChangeProjection_comp_qShift R A q) (baseChangeProjection_comp_qShift A K qA)
    (congrArg (qShift K)
      (AlgHom.units_map_units_map_algebraMap (IsScalarTower.toAlgHom R A K) q))
    (baseChangeProjection_comp_qShift R K q)
    (baseChangeProjection_comp_baseChangeProjection R A K) E K dim(K)

variable {q E}

/-- Arbitrary change of coefficients preserves the geometric degree condition. -/
theorem HasNonpositiveGeometricInvariantDegrees.qShiftPullback
    (h : HasNonpositiveGeometricInvariantDegrees q E) :
    HasNonpositiveGeometricInvariantDegrees qA (D(A).obj E) := by
  intro K _ _ _
  let : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := .of_algebraMap_eq' rfl
  exact (hasNonpositiveInvariantDegreesAt_qShiftPullback_iff q E A K).mpr (h K)

/-- It suffices to check extensions jointly lifting every geometric point.
The family need not be finite, and the individual maps need not be flat. -/
theorem hasNonpositiveGeometricInvariantDegrees_iff_of_lifts
    {ι : Type*} (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (hc : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], ∃ i, Nonempty (B i →ₐ[R] K)) :
    HasNonpositiveGeometricInvariantDegrees q E ↔
      ∀ i, HasNonpositiveGeometricInvariantDegrees (qK(B i)) (D(B i).obj E) := by
  refine ⟨fun h i ↦ h.qShiftPullback (B i), fun h K _ _ _ ↦ ?_⟩
  obtain ⟨i, ⟨f⟩⟩ := hc K
  let : Algebra (B i) K := f.toRingHom.toAlgebra
  have : IsScalarTower R (B i) K := .of_algHom f
  exact (hasNonpositiveInvariantDegreesAt_qShiftPullback_iff q E (B i) K).mp (h i K)

/-- For finite type families, joint surjectivity on ordinary spectra suffices. -/
theorem hasNonpositiveGeometricInvariantDegrees_iff_of_cover
    {ι : Type*} (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    [∀ i, Algebra.FiniteType R (B i)]
    (hc : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B i)))) :
    HasNonpositiveGeometricInvariantDegrees q E ↔
      ∀ i, HasNonpositiveGeometricInvariantDegrees (qK(B i)) (D(B i).obj E) := by
  apply hasNonpositiveGeometricInvariantDegrees_iff_of_lifts B
  intro K _ _ _
  obtain ⟨i, hi⟩ := hc (PrimeSpectrum.comap (algebraMap R K) ⊥)
  exact ⟨i, PrimeSpectrum.nonempty_algHom_iff_mem_range_comap.mpr hi⟩

/-- Only geometric-fiber isomorphisms are needed to identify the two conditions.
No choice compatible in the geometric point is required. -/
theorem hasNonpositiveGeometricInvariantDegrees_iff_of_fiberIso
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Nonempty (D(K).obj E ≅ D(K).obj F)) :
    HasNonpositiveGeometricInvariantDegrees q E ↔ HasNonpositiveGeometricInvariantDegrees q F := by
  exact ⟨fun h K _ _ _ ↦ (hasNonpositiveInvariantDegreesAt_iff_of_iso (hi K).some).mp (h K),
    fun h K _ _ _ ↦ (hasNonpositiveInvariantDegreesAt_iff_of_iso (hi K).some).mpr (h K)⟩

/-- Transport the geometric degree condition along a horizontal isomorphism. -/
theorem hasNonpositiveGeometricInvariantDegrees_iff_of_iso (i : E ≅ F) :
    HasNonpositiveGeometricInvariantDegrees q E ↔ HasNonpositiveGeometricInvariantDegrees q F :=
  hasNonpositiveGeometricInvariantDegrees_iff_of_fiberIso fun K _ _ _ ↦ ⟨D(K).mapIso i⟩

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
