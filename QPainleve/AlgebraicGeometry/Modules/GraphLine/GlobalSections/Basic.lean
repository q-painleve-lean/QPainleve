/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Affine

/-! # Derived global sections of graph lines -/

public noncomputable section

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Derived global sections of a graph line form an invertible module in degree zero. -/
theorem singleDegreeProperty_derivedGlobalSections_of_derivedGraphLineProperty
    {K : DerivedCategory X.Modules} (hK : (X ↘ Spec (.of R)).derivedGraphLineProperty K) :
    singleDegreeProperty R 0 1 ((derivedGlobalSections R X).obj K) := by
  obtain ⟨s, hs, L, ⟨e⟩⟩ :=
    ((X ↘ Spec (.of R)).derivedGraphLineProperty_iff_exists_closed K).mp hK
  have : s.section_.IsOver (Spec (.of R)) := ⟨by rw [s.id]; simp [specOverSpec_over]⟩
  exact (singleDegreeProperty_one_iff _).mpr ⟨_, L.invertible_moduleSpecΓ_of,
    ⟨(derivedGlobalSections R X).mapIso e ≪≫
      derivedGlobalSectionsSinglePushforwardIso R s.section_ L.obj 0⟩⟩

end AlgebraicGeometry.Scheme.Modules
