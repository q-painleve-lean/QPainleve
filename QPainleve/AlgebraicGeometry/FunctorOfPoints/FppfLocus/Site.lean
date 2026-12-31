/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-! # Pointwise recognition of a covering sieve in the algebraic fppf topology -/

open CategoryTheory Opposite TauCeti.FunctorOfPoints

public section

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {A : CommAlgCat.{u} R}
    {Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop}

/-- When membership in a sieve depends only on the test algebra, the sieve
covers exactly when that condition holds fppf locally around each prime.
Openness of flat maps of finite presentation gives a finite subcover. -/
theorem mem_fppfTopologyAlgebraic_iff_fppfLocally {S : Sieve (op A)}
    (hS : ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B), S f.op ↔ Q B) :
    S ∈ fppfTopologyAlgebraic R (op A) ↔ FppfLocally Q A := by
  rw [fppfLocally_iff]
  constructor
  · intro h x
    obtain ⟨n, B, f, hf, hp, hs⟩ := mem_fppfTopologyAlgebraic_iff.mp h
    obtain ⟨hfl, hc⟩ := (TauCeti.faithfullyFlat_pi_iff _).mp hf
    obtain ⟨i, hi⟩ := hc x
    let : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
    have : IsScalarTower R A (B i) := .of_algebraMap_eq fun r ↦ ((f i).hom.commutes r).symm
    exact ⟨B i, inferInstance, inferInstance, inferInstance, inferInstance, hfl i,
      hp i, hi, (hS (f i)).mp (hs i)⟩
  · intro h
    choose B cr a b t hf hp hx hq using h
    have ho (x : PrimeSpectrum A) :
        IsOpen (Set.range (PrimeSpectrum.comap (algebraMap A (B x)))) :=
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := A) (S := B x)).isOpen_range
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ ho
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
    let C (i : s) := CommAlgCat.of R (B i)
    let f (i : s) : A ⟶ C i := CommAlgCat.ofHom (IsScalarTower.toAlgHom R A (B i))
    have hc : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat := by
      refine (TauCeti.faithfullyFlat_pi_iff _).mpr ⟨fun i ↦ ?_, fun x ↦ ?_⟩
      · change (algebraMap A (B i)).Flat
        exact RingHom.flat_algebraMap_iff.mpr (hf i)
      · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
        exact ⟨⟨i, hi⟩, hxi⟩
    have hs' (i : s) : S (f i).op := (hS (f i)).mpr (hq i)
    apply (fppfTopologyAlgebraic R).superset_covering
      ((Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr hs'))
    rw [fppfTopologyAlgebraic_def]
    refine Precoverage.generate_mem_toGrothendieck
      ((ofArrows_mem_fppfPrecoverageAlgebraic_iff _).mpr ⟨hc, fun i ↦ ?_⟩)
    exact RingHom.finitePresentation_algebraMap.mpr (hp i)

end TauCeti.CommAlgCat
