/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Unit.Euler
public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.GlobalSections.Derived

/-! # The graded structure-sheaf test for perfect complexes on proper schemes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open TauCeti.AlgebraicGeometry TauCeti.DerivedDeRham TauCeti.AlgebraicGeometry.Coherent
open DerivedCategory CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

local notation "E" => (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (𝟙_ X.Modules))

section

variable (k : Type u) [CommRing k] [IsSemisimpleRing k] [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]

/-- The graded module of maps from the structure sheaf to a bounded coherent complex
is finitely generated and supported in finitely many degrees. -/
theorem finite_unitHomShift_of_DCohBounded (hK : DCohBounded X K) :
    (∀ i : ℤ, Module.Finite k (E ⟶ K⟦i⟧)) ∧ {i : ℤ | ¬ Subsingleton (E ⟶ K⟦i⟧)}.Finite :=
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  (isPerfect_derivedGlobalSections_iff k K).mp
    (isPerfect_derivedGlobalSections_of_DCohBounded k hK)

end

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]

/-- The length Euler characteristic is the Euler pairing with the structure sheaf. -/
theorem derivedLengthEulerChar_eq_finsum_unitHomShift (hK : DCohBounded X K) :
    derivedLengthEulerChar k K =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank k (E ⟶ K⟦i⟧) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  rw [← homologyEulerChar_derivedGlobalSections k hK,
    homologyEulerChar_derivedGlobalSections_eq_finsum]

end AlgebraicGeometry.Scheme.Modules
