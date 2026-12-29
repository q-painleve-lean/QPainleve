/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Bottom
import Mathlib.Order.Int.LeastGreatest

/-! # Lower cohomological bounds detected by closed point sheaves -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
  TauCeti.AlgebraicGeometry.Coherent

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

variable [IsLocallyNoetherian X] {K : DerivedCategory X.Modules}

/-- If cohomology below degree `b` is coherent and supported on closed points,
its vanishing can be tested by maps from point sheaves in those degrees. -/
theorem isGE_iff_subsingleton_hom_from_skyscraperResidueField (a b : ℤ)
    [K.IsGE a] (hq : ∀ i ∈ Set.Ico a b, ((homologyFunctor _ i).obj K).IsQuasicoherent)
    (hf : ∀ i ∈ Set.Ico a b, ((homologyFunctor _ i).obj K).IsFiniteType)
    (hs : ∀ i ∈ Set.Ico a b, ((homologyFunctor _ i).obj K).stalkSupport ⊆ closedPoints X) :
    K.IsGE b ↔ ∀ i ∈ Set.Ico a b, ∀ x : X, IsClosed ({x} : Set X) →
      Subsingleton ((singleFunctor _ i).obj (skyscraperResidueField x) ⟶ K) := by
  constructor
  · intro hb i hi x _
    exact subsingleton_of_forall_eq 0 fun f ↦
      TStructure.t.zero_of_isLE_of_isGE f i b hi.2 inferInstance hb
  · intro h
    rw [isGE_iff]
    intro i hi
    by_contra hn
    have hbound : ∀ n : ℤ, ¬IsZero ((homologyFunctor _ n).obj K) → a ≤ n :=
      fun n hn ↦ le_of_not_gt fun hna ↦ hn (isZero_of_isGE K a n hna)
    obtain ⟨j, hj, hjmin⟩ := Int.exists_least_of_bdd
      (P := fun n ↦ ¬IsZero ((homologyFunctor _ n).obj K))
      ⟨a, hbound⟩ ⟨i, hn⟩
    have hjb : j ∈ Set.Ico a b := ⟨hbound j hj, (hjmin i hn).trans_lt hi⟩
    have : K.IsGE j := (isGE_iff _ _).mpr fun n hnj ↦
      Classical.byContradiction fun hne ↦ hnj.not_ge (hjmin n hne)
    have := hq j hjb
    have := hf j hjb
    exact hj ((isZero_homology_iff_subsingleton_hom_from_skyscraperResidueField
      j (hs j hjb)).mpr (h j hjb))

end AlgebraicGeometry.Scheme.Modules
