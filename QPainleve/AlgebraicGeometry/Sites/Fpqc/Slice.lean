/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-! # Testing the stack condition on flat covers in a slice -/

public noncomputable section

open CategoryTheory Bicategory Opposite

universe u v w

namespace AlgebraicGeometry.Scheme

/-- Test a predicate on slice fpqc covering presieves using flat families over the base. -/
theorem of_mem_fpqcPrecoverage_comap {B : Scheme.{u}}
    {P : ∀ {Y : Over B}, Presieve Y → Prop}
    (h : ∀ {Y : Over B} {J : Type (u + 1)} {T : J → Over B} (f : ∀ i, T i ⟶ Y),
      (∀ i, Flat (f i).left) →
      Sieve.ofArrows _ (fun i ↦ (f i).left) ∈ fpqcTopology Y.left →
      P (Presieve.ofArrows T f)) (Y : Over B) (R : Presieve Y)
    (hR : R ∈ fpqcPrecoverage.comap (Over.forget B) Y) : P R := by
  obtain ⟨J, T, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR
  exact h f ((ofArrows_mem_precoverage_iff _).mp hR.2).2
    (Precoverage.generate_mem_toGrothendieck hR)

/-- It suffices to check descent on flat covering families after forgetting
the structure morphism to the base. -/
theorem isStack_over_fpqc_of_flat {B : Scheme.{u}}
    {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{v, w}}
    (h : ∀ {Y : Over B} {J : Type (u + 1)} {T : J → Over B} (f : ∀ i, T i ⟶ Y),
      (∀ i, Flat (f i).left) →
      Sieve.ofArrows _ (fun i ↦ (f i).left) ∈ fpqcTopology Y.left →
      F.IsStackFor (Presieve.ofArrows T f)) :
    F.IsStack (fpqcTopology.over B) := by
  rw [over_toGrothendieck_eq_toGrothendieck_comap_forget]
  exact Pseudofunctor.IsStack.of_precoverage (of_mem_fpqcPrecoverage_comap
    (P := fun R ↦ F.IsStackFor R) h)

end AlgebraicGeometry.Scheme
