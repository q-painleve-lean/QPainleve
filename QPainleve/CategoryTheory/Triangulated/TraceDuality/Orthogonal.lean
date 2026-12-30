/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Basic
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Generators
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Orthogonality and coevaluation under trace duality -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.Linear.hasTraceDuality

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
  {k : Type*} [CommSemiring k] [Linear k C] {P E X : C} {d : ℤ}
  {τ : (P ⟶ E⟦d⟧) →ₗ[k] k}

/-- Trace duality detects vanishing in complementary degrees even for nonlinear shifts. -/
theorem subsingleton_hom_shift_iff (hX : hasTraceDuality τ X) (n : ℤ)
    [Module.Projective k (P ⟶ X⟦d - n⟧)] :
    Subsingleton (X ⟶ E⟦n⟧) ↔ Subsingleton (P ⟶ X⟦d - n⟧) := by
  let e := (shiftFunctorAdd' C n (d - n) d (by lia)).app E
  let f := Equiv.ofBijective _ ((hasTraceDuality_iff τ X).mp hX (d - n))
  calc
    _ ↔ Subsingleton (X⟦d - n⟧ ⟶ E⟦n⟧⟦d - n⟧) :=
      (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C (d - n))).homEquiv.subsingleton_congr
    _ ↔ Subsingleton (X⟦d - n⟧ ⟶ E⟦d⟧) := e.symm.homToEquiv.subsingleton_congr
    _ ↔ Subsingleton (Module.Dual k (P ⟶ X⟦d - n⟧)) := f.subsingleton_congr
    _ ↔ _ := Module.subsingleton_dual_iff k

/-- The two graded Hom spaces vanish simultaneously. -/
theorem forall_subsingleton_hom_shift_iff (hX : hasTraceDuality τ X)
    [∀ n : ℤ, Module.Projective k (P ⟶ X⟦n⟧)] :
    (∀ n : ℤ, Subsingleton (X ⟶ E⟦n⟧)) ↔ ∀ n : ℤ, Subsingleton (P ⟶ X⟦n⟧) := by
  constructor
  · intro h n
    simpa using (hX.subsingleton_hom_shift_iff (d - n)).mp (h _)
  · exact fun h n ↦ (hX.subsingleton_hom_shift_iff n).mpr (h _)

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- Trace duality interchanges the left and right orthogonals of the two envelopes. -/
theorem leftOrthogonal_iff_rightOrthogonal (hX : hasTraceDuality τ X)
    [∀ n : ℤ, Module.Projective k (P ⟶ X⟦n⟧)] :
    (singleton E).triangEnvelope.leftOrthogonal X ↔
      (singleton P).triangEnvelope.rightOrthogonal X := by
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff,
    rightOrthogonal_triangEnvelope, rightOrthogonal_shiftClosure_iff]
  simpa only [subsingleton_iff_forall_eq (0 : _ ⟶ _), singleton_iff, forall_eq'] using
    hX.forall_subsingleton_hom_shift_iff

/-- In a distinguished triangle, right orthogonality of the fibre characterizes
the universal property of the second map against all shifts of the trace target. -/
theorem rightOrthogonal_obj₁_iff_bijective_precomp {T : Triangle C}
    (hB : hasTraceDuality τ T.obj₁) [∀ n : ℤ, Module.Projective k (P ⟶ T.obj₁⟦n⟧)]
    (hT : T ∈ distTriang _) :
    (singleton P).triangEnvelope.rightOrthogonal T.obj₁ ↔
      ∀ n : ℤ, Function.Bijective (fun g : T.obj₃ ⟶ E⟦n⟧ ↦ T.mor₂ ≫ g) :=
  hB.leftOrthogonal_iff_rightOrthogonal.symm.trans
    (leftOrthogonal_obj₁_iff_bijective_precomp hT E)

end CategoryTheory.Linear.hasTraceDuality
