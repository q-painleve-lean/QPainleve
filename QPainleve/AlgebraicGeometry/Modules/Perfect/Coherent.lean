/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Bounded

/-! # Coherent cohomology of perfect complexes -/

public section

open CategoryTheory DerivedCategory

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry Scheme.Modules

universe w u

/-- On a locally Noetherian scheme every perfect complex has coherent
cohomology, without any quasi-compactness assumption. -/
theorem DCoh.of_isPerfect {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    [IsLocallyNoetherian X] {K : DerivedCategory X.Modules} (hK : isPerfect X K) :
    DCoh X K := by
  choose U hx P hP he using (isPerfect_iff K).mp hK
  let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  refine (DCoh.mem_iff_of_iSup_eq_top U
    (eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩) K).mpr fun x ↦ ?_
  obtain ⟨e⟩ := he x
  refine (DCoh _).prop_of_iso e (DCoh.mem_iff.mpr ((homologyIn_iff _).mp
    (homologyIn_Q_obj (P := isFinitePresentation _) fun i ↦ ?_)))
  exact (((isStrictlyPerfect_iff _).mp (hP x)).2 i).2

/-- A perfect complex with compact cohomological support on a locally Noetherian
scheme has bounded coherent cohomology. -/
theorem DCohBounded.of_isPerfect_of_isCompact_cohomologySupport
    {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [IsLocallyNoetherian X]
    {K : DerivedCategory X.Modules} (hK : isPerfect X K) (hc : IsCompact (cohomologySupport K)) :
    DCohBounded X K :=
  DCohBounded.mem_iff.mpr ⟨DCoh.of_isPerfect hK,
    bounded_of_isPerfect_of_isCompact_cohomologySupport hK hc⟩

end TauCeti.AlgebraicGeometry.Coherent
