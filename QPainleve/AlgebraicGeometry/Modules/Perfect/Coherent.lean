/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import QPainleve.AlgebraicGeometry.Modules.Perfect.Bounded

/-! # Coherent cohomology of perfect complexes -/

public section

open CategoryTheory DerivedCategory

universe w u

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

/-- On a locally Noetherian scheme the cohomology sheaves of a perfect complex are coherent. -/
theorem DCoh.of_isPerfect [IsLocallyNoetherian X] (hK : isPerfect X K) : DCoh X K := by
  choose U hxU P hP he using (isPerfect_iff K).mp hK
  let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  refine (DCoh.mem_iff_of_iSup_eq_top U
    (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩) K).2 fun x ↦ ?_
  obtain ⟨e⟩ := he x
  exact (DCoh _).prop_of_iso e (DCoh.mem_iff.mpr ((homologyIn_iff _).mp
    (homologyIn_Q_obj (P := isFinitePresentation _)
      fun i ↦ (((isStrictlyPerfect_iff _).1 (hP x)).2 i).2)))

/-- A perfect complex on a Noetherian scheme has bounded coherent cohomology. -/
theorem DCohBounded.of_isPerfect [IsNoetherian X] (hK : isPerfect X K) : DCohBounded X K :=
  DCohBounded.mem_iff.mpr ⟨DCoh.of_isPerfect hK,
    bounded_of_isPerfect_of_isCompact_cohomologySupport hK
      (TopologicalSpace.NoetherianSpace.isCompact _)⟩

end TauCeti.AlgebraicGeometry.Coherent
