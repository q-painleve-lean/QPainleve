/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.Derived
public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.GlobalSections.Single
public import QPainleve.AlgebraicGeometry.Cohomology.Proper.DerivedGlobalSections
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Euler.Additive
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation

/-! # The Euler characteristic of derived global sections -/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

local notation "F" => derivedGlobalSections k X

variable [IsProper (X ↘ Spec (.of k))]

/-- On a proper scheme over a field the alternating sum of the dimensions
of hypercohomology is the alternating sum of the length Euler characteristics
of the cohomology sheaves. -/
theorem homologyEulerChar_derivedGlobalSections {K : DerivedCategory X.Modules}
    (hK : DCohBounded X K) :
    homologyEulerChar ((F).obj K) = derivedLengthEulerChar k K := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let P : ObjectProperty (DerivedCategory X.Modules) := fun L ↦
    DCohBounded X L ∧ homologyEulerChar ((F).obj L) = derivedLengthEulerChar k L
  have : P.IsClosedUnderIsomorphisms := by
    refine ⟨fun {A B} e h ↦ ⟨(DCohBounded X).prop_of_iso e h.1, ?_⟩⟩
    rw [← homologyEulerChar_eq_of_iso ((F).mapIso e), ← derivedLengthEulerChar_eq_of_iso k e]
    exact h.2
  have : P.IsTriangulatedClosed₂ := by
    refine ⟨fun T hT h₁ h₃ ↦ P.le_isoClosure _ ?_⟩
    refine ⟨(DCohBounded X).ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1, ?_⟩
    have he := homologyEulerChar_eq_add_of_distTriang ((F).map_distinguished T hT)
      (isPerfect_derivedGlobalSections_of_DCohBounded k h₁.1)
      (isPerfect_derivedGlobalSections_of_DCohBounded k h₃.1)
    rw [derivedLengthEulerChar_eq_add_of_distTriang k hT h₁.1 h₃.1, ← h₁.2, ← h₃.2]
    exact he
  refine (P.prop_of_bounded_of_homology (X := K) (DCohBounded.mem_iff.mp hK).2
    (fun i ↦ ⟨(DCohBounded.singleFunctor_obj_mem_iff _ _).mpr
      (DCoh.mem_iff.mp (DCohBounded.mem_iff.mp hK).1 i), ?_⟩)).2
  rw [homologyEulerChar_derivedGlobalSections_singleFunctor, derivedLengthEulerChar_singleFunctor]

end AlgebraicGeometry.Scheme.Modules
