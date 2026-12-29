/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Exact

/-! # The square-zero ideal of maps with zero outer components -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]

variable (R : Type*) [Semiring R] [Linear R C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]

variable [HasZeroObject C] [Pretriangulated C] {T U : Triangle C}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _)
    (ho : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₃, g = 0)

variable {V : Triangle C} (hV : V ∈ distTriang _)

@[reassoc]
theorem crossMap_comp (g : T.obj₃ ⟶ U.obj₁) (f : U ⟶ V) :
    crossMap R hT hU g ≫ f = crossMap R hT hV (g ≫ f.hom₁) := by
  ext <;> simp [f.comm₁]

@[reassoc]
theorem comp_crossMap (f : T ⟶ U) (g : U.obj₃ ⟶ V.obj₁) :
    f ≫ crossMap R hU hV g = crossMap R hT hV (f.hom₃ ≫ g) := by
  ext <;> simp [f.comm₂_assoc]

@[reassoc]
theorem crossMap_comp_crossMap (f : T.obj₃ ⟶ U.obj₁) (g : U.obj₃ ⟶ V.obj₁) :
    crossMap R hT hU f ≫ crossMap R hU hV g = 0 := by
  rw [crossMap_comp R hT hU hV]
  simp

include hT hU ho in
/-- Composing a map trivial at both ends with one trivial at the first
vertex gives zero. Only the first pair of triangles needs orthogonality. -/
theorem comp_eq_zero_of_outerComponents_eq_zero {f : T ⟶ U} {g : U ⟶ V}
    (hf : outerComponents R T U f = 0) (hg : g.hom₁ = 0) : f ≫ g = 0 := by
  obtain ⟨a, rfl⟩ := (exact_crossMap_outerComponents R hT hU ho f).mp hf
  ext <;> simp [g.comm₁, hg]

end CategoryTheory.Pretriangulated.Triangle
