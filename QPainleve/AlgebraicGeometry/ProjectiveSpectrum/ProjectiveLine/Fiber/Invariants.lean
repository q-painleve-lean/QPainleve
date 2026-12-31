/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.Zero
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-! # Rank and degree of the fibres of a bundle on the relative projective line -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (E : FiniteLocallyFreeSheaf (projectiveLine R))

local notation "Eₛ(" S ")" =>
  Functor.obj (FiniteLocallyFreeSheaf.pullback (baseChangeProjection R S)) E

local notation "κ(" p ")" => Ideal.ResidueField (PrimeSpectrum.asIdeal p)

/-- The rank on the projective line over a residue field. -/
def fiberRank (p : PrimeSpectrum R) : ℕ :=
  (Eₛ(κ(p))).rank (genericPoint (projectiveLine κ(p)))

/-- The degree on the projective line over a residue field. -/
def fiberDegree (p : PrimeSpectrum R) : ℤ :=
  FiniteLocallyFreeSheaf.degree κ(p) Eₛ(κ(p))

/-- The rank of the fibre can be read at any point above the residue field. -/
theorem fiberRank_eq (p : PrimeSpectrum R) (x : projectiveLine κ(p)) :
    fiberRank E p = E.rank (baseChangeProjection R κ(p) x) := by
  let B := Eₛ(κ(p))
  have h := (B.toFixedRank (x := genericPoint (projectiveLine κ(p))) rfl).rank_apply x
  rw [FiniteLocallyFreeSheaf.toFixedRank_obj] at h
  exact h.symm.trans (FiniteLocallyFreeSheaf.rank_pullback_apply _ _ _)

/-- The rank at every point of the total space is given by the
rank of the fibre over its image. -/
theorem fiberRank_apply (x : projectiveLine R) :
    fiberRank E ((projectiveLine R ↘ Spec (.of R)) x) = E.rank x := by
  let f := projectiveLine R ↘ Spec (.of R)
  let p : PrimeSpectrum R := f x
  let K := p.asIdeal.ResidueField
  let y := genericPoint (projectiveLine K)
  rw [fiberRank_eq E p y]
  refine E.rank.apply_eq_of_isPreconnected
    (f.isConnected_preimage_singleton (f x)).isPreconnected ?_ rfl
  change f (baseChangeProjection R K y) = p
  refine (congrArg (fun g ↦ g y) (isPullback_baseChangeProjection R K).w).trans ?_
  change PrimeSpectrum.comap (algebraMap R K) ((projectiveLine K ↘ Spec (.of K)) y) = p
  exact (PrimeSpectrum.residueField_comap p).le ⟨(projectiveLine K ↘ Spec (.of K)) y, rfl⟩

/-- Pulling a bundle back to a new relative line pulls its fibre rank
back along the corresponding map of prime spectra. -/
@[simp]
theorem fiberRank_pullback (S : Type u) [CommRing S] [Algebra R S] (q : PrimeSpectrum S) :
    fiberRank Eₛ(S) q = fiberRank E (PrimeSpectrum.comap (algebraMap R S) q) := by
  let f := projectiveLine S ↘ Spec (.of S)
  obtain ⟨x, hx⟩ := (f.isConnected_preimage_singleton q).nonempty
  change f x = q at hx
  rw [← hx, fiberRank_apply, FiniteLocallyFreeSheaf.rank_pullback_apply, ← fiberRank_apply E]
  exact congrArg (fiberRank E) (congrArg (fun g ↦ g x) (isPullback_baseChangeProjection R S).w)

/-- The degree of the fibre is the degree of the pullback along the
projection from the line over the residue field. -/
theorem fiberDegree_eq (p : PrimeSpectrum R) :
    fiberDegree E p = FiniteLocallyFreeSheaf.degree κ(p) Eₛ(κ(p)) := (rfl)

/-- A fibre has rank zero exactly when its bundle vanishes. -/
theorem fiberRank_eq_zero_iff (p : PrimeSpectrum R) :
    fiberRank E p = 0 ↔ Limits.IsZero (Eₛ(κ(p))).obj := by
  rw [FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero]
  refine ⟨fun h x ↦ ?_, fun h ↦ h (genericPoint _)⟩
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply, ← fiberRank_eq, h]

/-- There is no degree contribution on the rank-zero locus. -/
theorem fiberDegree_eq_zero_of_fiberRank_eq_zero (p : PrimeSpectrum R)
    (h : fiberRank E p = 0) : fiberDegree E p = 0 := by
  have hz := (fiberRank_eq_zero_iff E p).mp h
  rw [fiberDegree_eq, FiniteLocallyFreeSheaf.degree_def,
    Scheme.Modules.eulerCharBelow_eq_zero_of_isZero _ hz,
    (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp hz,
    Nat.cast_zero, zero_mul, sub_zero]

variable {E} {F : FiniteLocallyFreeSheaf (projectiveLine R)}

/-- Isomorphic bundles have the same fibre ranks. -/
theorem fiberRank_eq_of_iso (e : E.obj ≅ F.obj) : fiberRank E = fiberRank F := by
  funext p
  rw [fiberRank_eq E p (genericPoint _), fiberRank_eq F p (genericPoint _),
    FiniteLocallyFreeSheaf.rank_eq_of_iso e]

/-- Isomorphic bundles have the same fibre degrees. -/
theorem fiberDegree_eq_of_iso (e : E.obj ≅ F.obj) : fiberDegree E = fiberDegree F := by
  funext p
  rw [fiberDegree_eq, fiberDegree_eq]
  apply FiniteLocallyFreeSheaf.degree_congr
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact (Scheme.Modules.pullback _).mapIso e

end TauCeti.AlgebraicGeometry.projectiveLine
