/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Unit.Detection
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Euler.Basic
import TauCeti.Algebra.Homology.ModuleCat.Perfect.Semisimple

/-! # Finiteness and Euler characteristic via the structure sheaf -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open TauCeti.DerivedDeRham
open DerivedCategory CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

variable (K : DerivedCategory X.Modules)

local notation "E" => (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (𝟙_ X.Modules))
local notation "F" => derivedGlobalSections R X

/-- Over a semisimple base, perfection of derived sections amounts to finiteness
of the graded module represented by the structure sheaf. -/
theorem isPerfect_derivedGlobalSections_iff [IsSemisimpleRing R] :
    IsPerfect R ((F).obj K) ↔
      (∀ i : ℤ, Module.Finite R (E ⟶ K⟦i⟧)) ∧ {i : ℤ | ¬ Subsingleton (E ⟶ K⟦i⟧)}.Finite := by
  rw [isPerfect_iff_of_isSemisimpleRing]
  simp only [isZero_homology_derivedGlobalSections_iff]
  exact and_congr_left' (forall_congr' fun i ↦
    (Module.Finite.equiv_iff (unitHomShiftLinearEquivHomologyDerivedGlobalSections R K i)).symm)

/-- Alternating rank sum computed on maps from the structure sheaf. The two
totalized Euler characteristics agree even without finiteness assumptions. -/
theorem homologyEulerChar_derivedGlobalSections_eq_finsum :
    homologyEulerChar ((F).obj K) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank R (E ⟶ K⟦i⟧) := by
  rw [homologyEulerChar_def]
  exact finsum_congr fun i ↦ congrArg (fun r : ℕ ↦ (i.negOnePow : ℤ) * r)
    (unitHomShiftLinearEquivHomologyDerivedGlobalSections R K i).finrank_eq.symm

end AlgebraicGeometry.Scheme.Modules
