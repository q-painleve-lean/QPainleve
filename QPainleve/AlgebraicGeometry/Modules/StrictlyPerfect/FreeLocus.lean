/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.FreeLocus
public import QPainleve.Algebra.Homology.Boundaries.Map
public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import QPainleve.CategoryTheory.ObjectProperty.Boundaries

/-! # Vector bundle boundaries on an open containing the codimension-one points -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

variable {X : Scheme.{u}} {K : CochainComplex X.Modules ℤ}

variable [IsLocallyNoetherian X]

/-- The boundary sheaves are coherent, even when they are not vector bundles. -/
theorem isFinitePresentation_boundaries (h : isStrictlyPerfect X K) (i : ℤ) :
    (kernel (K.homologyπ i)).IsFinitePresentation := by
  have ht (n : ℤ) : isFinitePresentation X (K.X n) :=
    (((isStrictlyPerfect_iff K).mp h).2 n).2
  exact (isFinitePresentation X).prop_boundaries_of_prop_X_prev_X_next K i (ht _) (ht _) (ht _)

/-- Finite local freeness of boundaries on an open can be checked either before
or after forming the restricted complex. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_boundaries_pullback_iff
    {X U : Scheme.{u}} {ι : Type*} {c : ComplexShape ι}
    (j : U ⟶ X) [Flat j] (K : HomologicalComplex X.Modules c) (i : ι) :
    isFiniteLocallyFree U (kernel
      ((((pullback j).mapHomologicalComplex c).obj K).homologyπ i)) ↔
      isFiniteLocallyFree U ((pullback j).obj (kernel (K.homologyπ i))) :=
  (isFiniteLocallyFree U).prop_iff_of_iso ((pullback j).mapBoundariesIso K i)

/-- A bounded complex of bundles on a normal integral scheme can be restricted
to one open containing every point of codimension at most one so that all the
boundary sheaves become vector bundles at once. -/
theorem exists_isFiniteLocallyFree_boundaries [IsIntegral X] [IsNormalScheme X]
    (h : isStrictlyPerfect X K) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ (∀ p : CodimensionOnePoint X, (p : X) ∈ U) ∧
      ∀ i, isFiniteLocallyFree U.toScheme
        (kernel ((((pullback U.ι).mapHomologicalComplex (.up ℤ)).obj K).homologyπ i)) := by
  obtain ⟨s, hs⟩ := h.support
  let f (i : s) := kernel.ι (K.homologyπ (i : ℤ)) ≫ K.iCycles (i : ℤ)
  have : ∀ i : s, (kernel (K.homologyπ (i : ℤ))).IsFinitePresentation :=
    fun i ↦ h.isFinitePresentation_boundaries _
  obtain ⟨U, hU, hp, hb⟩ := exists_forall_isFiniteLocallyFree_pullback_of_mono
    (M := fun i : s ↦ kernel (K.homologyπ (i : ℤ))) (E := fun i ↦ K.X (i : ℤ))
    (fun i ↦ (isStrictlyPerfect_iff _).mp h |>.2 i) f
  refine ⟨U, hU, hp, fun i ↦ (isFiniteLocallyFree_boundaries_pullback_iff U.ι K i).mpr ?_⟩
  by_cases hi : i ∈ s
  · exact hb ⟨i, hi⟩
  · exact (isFiniteLocallyFree U.toScheme).prop_of_isZero
      ((pullback U.ι).map_isZero (((hs i hi).of_mono (K.iCycles i)).of_mono (kernel.ι _)))

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
