/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.UnitEuler
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Coherent
public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.GlobalSections.Derived
import TauCeti.AlgebraicGeometry.Noetherian

/-! # The graded structure-sheaf test for perfect complexes on proper schemes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open TauCeti.AlgebraicGeometry TauCeti.DerivedDeRham TauCeti.AlgebraicGeometry.Coherent
open DerivedCategory CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
    [IsProper (X ↘ Spec (.of k))]

variable {K : DerivedCategory X.Modules}

local notation "E" => (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (𝟙_ X.Modules))
local notation "F" => derivedGlobalSections k X

/-- Derived global sections preserve perfection on a proper scheme over a field. -/
theorem isPerfect_derivedGlobalSections_of_isPerfect (hK : isPerfect X K) :
    IsPerfect k ((F).obj K) := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  exact isPerfect_derivedGlobalSections_of_DCohBounded k
    (DCohBounded.of_isPerfect_of_isCompact_cohomologySupport hK
      (TopologicalSpace.NoetherianSpace.isCompact _))

/-- The graded vector space of maps from the structure sheaf to a bounded coherent complex
is finite dimensional and supported in finitely many degrees. -/
theorem finite_unitHomShift_of_DCohBounded (hK : DCohBounded X K) :
    (∀ i : ℤ, Module.Finite k (E ⟶ K⟦i⟧)) ∧ {i : ℤ | ¬ Subsingleton (E ⟶ K⟦i⟧)}.Finite :=
  (isPerfect_derivedGlobalSections_iff k K).mp
    (isPerfect_derivedGlobalSections_of_DCohBounded k hK)

/-- The length Euler characteristic is the Euler pairing with the structure sheaf. -/
theorem derivedLengthEulerChar_eq_finsum_unitHomShift (hK : DCohBounded X K) :
    derivedLengthEulerChar k K =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank k (E ⟶ K⟦i⟧) := by
  rw [← homologyEulerChar_derivedGlobalSections k hK,
    homologyEulerChar_derivedGlobalSections_eq_finsum]

end AlgebraicGeometry.Scheme.Modules
