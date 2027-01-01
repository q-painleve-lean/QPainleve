/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.InvariantDegree
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.BaseChange
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Horizontal.Basic
import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Rational

/-! # Rigidity on geometric fibers of a projective-line difference connection -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {R : Type u} [CommRing R] {I : (projectiveLine R).IdealSheafData}
    {q : Rˣ} {E F : RelativeDifferenceConnection (qShift R q).hom I}
    {K : Type u} [Field K] [Algebra R K]

local notation "D" => qShiftPullback q K I
local notation "σK" => qShift K (Units.map (RingHom.toMonoidHom (algebraMap R K)) q)
local notation "πK" => baseChangeProjection R K
local notation "dimK" =>
  le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine K) K)

variable (hE : HasNonpositiveInvariantDegreesAt q E K)
    (hF : HasNonpositiveInvariantDegreesAt q F K)
    (hr : fiberRank E.sheaf (PrimeSpectrum.comap (algebraMap R K) ⊥) ≤
      fiberRank F.sheaf (PrimeSpectrum.comap (algebraMap R K) ⊥))
    (hd : 0 < fiberDegree E.sheaf (PrimeSpectrum.comap (algebraMap R K) ⊥))
    (hle : fiberDegree F.sheaf (PrimeSpectrum.comap (algebraMap R K) ⊥) ≤
      fiberDegree E.sheaf (PrimeSpectrum.comap (algebraMap R K) ⊥))

include hr hd hle

private theorem fiber_bounds :
    ((D).obj E).sheaf.rank (genericPoint (projectiveLine K)) ≤
      ((D).obj F).sheaf.rank (genericPoint (projectiveLine K)) ∧
    0 < FiniteLocallyFreeSheaf.degree K ((D).obj E).sheaf ∧
    FiniteLocallyFreeSheaf.degree K ((D).obj F).sheaf ≤
      FiniteLocallyFreeSheaf.degree K ((D).obj E).sheaf := by
  rw [fiberRank_comap_bot E.sheaf K (genericPoint (projectiveLine K)),
    fiberRank_comap_bot F.sheaf K (genericPoint (projectiveLine K))] at hr
  rw [fiberDegree_comap_bot E.sheaf K] at hd hle
  rw [fiberDegree_comap_bot F.sheaf K] at hle
  rw [← qShiftPullback_obj_sheaf q E K] at hr hd hle
  rw [← qShiftPullback_obj_sheaf q F K] at hr hle
  exact ⟨hr, hd, hle⟩

include hE hF

/-- A nonzero regular horizontal morphism on a field-valued fiber is an isomorphism
under the invariant, rank and degree bounds at its image point. -/
theorem HasNonpositiveInvariantDegreesAt.isIso_of_ne_zero
    (f : (D).obj E ⟶ (D).obj F) (hf : f ≠ 0) : IsIso f := by
  have hn : Nonempty (I.comap (πK)).support.compl := hE.nonempty
  rw [← isIso_iff_of_reflects_iso f (toRational (σK) (I.comap (πK)))]
  obtain ⟨hr, hd, hle⟩ := fiber_bounds hr hd hle
  exact RationalDifferenceConnection.isIso_of_hasNonpositiveInvariantDegrees K dimK
    ((hasNonpositiveInvariantDegreesAt_iff K).mp hE)
    ((hasNonpositiveInvariantDegreesAt_iff K).mp hF) hr hd hle _
    (mt (toRational (σK) (I.comap (πK))).map_eq_zero_iff.mp hf)

/-- Over algebraically closed constants any regular horizontal morphism on the
fiber is a unique scalar multiple of a given nonzero one. -/
theorem HasNonpositiveInvariantDegreesAt.existsUnique_smul_eq [IsAlgClosed K]
    (f : (D).obj E ⟶ (D).obj F) (hf : f ≠ 0) (g : (D).obj E ⟶ (D).obj F) :
    ∃! c : K, c • f.hom.hom.hom = g.hom.hom.hom := by
  have hn : Nonempty (I.comap (πK)).support.compl := hE.nonempty
  have : (σK).hom.IsOver (Spec (.of K)) := ⟨qShift_hom_over K _⟩
  obtain ⟨hr, hd, hle⟩ := fiber_bounds hr hd hle
  exact RationalDifferenceConnection.existsUnique_smul_eq_of_horizontal K dimK
    ((hasNonpositiveInvariantDegreesAt_iff K).mp hE)
    ((hasNonpositiveInvariantDegreesAt_iff K).mp hF) hr hd hle _
    (mt (toRational (σK) (I.comap (πK))).map_eq_zero_iff.mp hf)
    ((toRational (σK) (I.comap (πK))).map g)

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
