/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Maps

/-! # The square-zero ideal of maps with zero outer components -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]

variable (T : Triangle C) (R : Type*) [Semiring R] [Linear R C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]

variable [HasZeroObject C] [Pretriangulated C] {U : Triangle C}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _)

variable {V : Triangle C} (hV : V ∈ distTriang _)

@[reassoc]
theorem crossMap_comp (g : T.obj₃ ⟶ U.obj₁) (f : U ⟶ V) :
    crossMap T R hT hU g ≫ f = crossMap T R hT hV (g ≫ f.hom₁) := by
  ext <;> simp [f.comm₁]

@[reassoc]
theorem comp_crossMap (f : T ⟶ U) (g : U.obj₃ ⟶ V.obj₁) :
    f ≫ crossMap U R hU hV g = crossMap T R hT hV (f.hom₃ ≫ g) := by
  ext <;> simp [f.comm₂_assoc]

@[reassoc]
theorem crossMap_comp_crossMap (f : T.obj₃ ⟶ U.obj₁) (g : U.obj₃ ⟶ V.obj₁) :
    crossMap T R hT hU f ≫ crossMap U R hU hV g = 0 := by
  rw [crossMap_comp T R hT hU hV]
  simp

include hU in
/-- Composing a map trivial at both ends with one trivial at the first
vertex gives zero. -/
theorem comp_eq_zero_of_outerComponents_eq_zero {f : T ⟶ U} {g : U ⟶ V}
    (hf : outerComponents T R U f = 0) (hg : g.hom₁ = 0) : f ≫ g = 0 := by
  rw [outerComponents_apply, ← Prod.mk_zero_zero, Prod.mk.injEq] at hf
  obtain ⟨a, ha⟩ := U.coyoneda_exact₂ hU f.hom₂ (by rw [← f.comm₂, hf.2, comp_zero])
  ext <;> simp [hf.1, hf.2, ha, g.comm₁, hg]

end CategoryTheory.Pretriangulated.Triangle
