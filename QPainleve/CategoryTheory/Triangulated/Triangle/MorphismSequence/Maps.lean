/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Algebra.Exact.Basic

/-!
# The morphism sequence of two triangles

Write the triangles as A → M → B → A[1] and A' → M' → B' → A'[1].
The maps below describe the obstruction to lifting a pair of maps on
A and B, and the ambiguity of such lifts.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]

variable (T : Triangle C) (R : Type*) [Semiring R] [Linear R C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]
    (U : Triangle C)

/-- Forget the middle component of a triangle morphism. -/
def outerComponents : (T ⟶ U) →ₗ[R] (T.obj₁ ⟶ U.obj₁) × (T.obj₃ ⟶ U.obj₃) where
  toFun f := (f.hom₁, f.hom₃)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem outerComponents_apply (f : T ⟶ U) :
    outerComponents T R U f = (f.hom₁, f.hom₃) := by rfl

theorem outerComponents_eq_zero_iff (f : T ⟶ U) :
    outerComponents T R U f = 0 ↔ f.hom₁ = 0 ∧ f.hom₃ = 0 := by
  rw [outerComponents_apply, ← Prod.mk_zero_zero, Prod.mk.injEq]

/-- Difference between the two composites in the square of connecting arrows. -/
def connectingDifference :
    ((T.obj₁ ⟶ U.obj₁) × (T.obj₃ ⟶ U.obj₃)) →ₗ[R] (T.obj₃ ⟶ U.obj₁⟦(1 : ℤ)⟧) where
  toFun p := T.mor₃ ≫ p.1⟦1⟧' - p.2 ≫ U.mor₃
  map_add' _ _ := by simp [Preadditive.comp_add, Preadditive.add_comp]; abel
  map_smul' _ _ := by simp [smul_sub]

@[simp] theorem connectingDifference_apply (p : (T.obj₁ ⟶ U.obj₁) × (T.obj₃ ⟶ U.obj₃)) :
    connectingDifference T R U p = T.mor₃ ≫ p.1⟦1⟧' - p.2 ≫ U.mor₃ := by rfl

/-- Difference one degree earlier. The minus sign in the deshifted
connecting morphism is built into inverse rotation. -/
def connectingRelation :
    ((T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₁) × (T.obj₃ ⟶ U.obj₃⟦(-1 : ℤ)⟧)) →ₗ[R] (T.obj₃ ⟶ U.obj₁) where
  toFun p := T.mor₃ ≫ p.1 + p.2 ≫ (show U.obj₃⟦(-1 : ℤ)⟧ ⟶ U.obj₁ from U.invRotate.mor₁)
  map_add' _ _ := by simp [Preadditive.comp_add, Preadditive.add_comp]; abel
  map_smul' _ _ := by simp [smul_add]

omit [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R] in
@[simp] theorem connectingRelation_apply
    (p : (T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₁) × (T.obj₃ ⟶ U.obj₃⟦(-1 : ℤ)⟧)) :
    connectingRelation T R U p =
      T.mor₃ ≫ p.1 + p.2 ≫ (show U.obj₃⟦(-1 : ℤ)⟧ ⟶ U.obj₁ from U.invRotate.mor₁) := by rfl

variable {U} [HasZeroObject C] [Pretriangulated C]
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _)

/-- A cross term induces a triangle map zero on both ends. -/
def crossMap : (T.obj₃ ⟶ U.obj₁) →ₗ[R] (T ⟶ U) where
  toFun f := {
    hom₁ := 0
    hom₂ := T.mor₂ ≫ f ≫ U.mor₁
    hom₃ := 0
    comm₁ := by simp [comp_distTriang_mor_zero₁₂_assoc T hT]
    comm₂ := by simp [comp_distTriang_mor_zero₁₂ U hU]
    comm₃ := by simp }
  map_add' _ _ := by ext <;> simp [Preadditive.comp_add, Preadditive.add_comp]
  map_smul' _ _ := by ext <;> simp

@[simp] theorem crossMap_apply_hom₁ (f : T.obj₃ ⟶ U.obj₁) :
    (crossMap T R hT hU f).hom₁ = 0 := by rfl

@[simp] theorem crossMap_apply_hom₂ (f : T.obj₃ ⟶ U.obj₁) :
    (crossMap T R hT hU f).hom₂ = T.mor₂ ≫ f ≫ U.mor₁ := by rfl

@[simp] theorem crossMap_apply_hom₃ (f : T.obj₃ ⟶ U.obj₁) :
    (crossMap T R hT hU f).hom₃ = 0 := by rfl

include hT hU in
/-- The connecting square is the only obstruction to lifting a pair of maps. -/
theorem exact_outerComponents_connectingDifference :
    Function.Exact (outerComponents T R U) (connectingDifference T R U) := by
  rintro ⟨a, b⟩
  constructor
  · intro h
    obtain ⟨f, hf, hg⟩ := complete_distinguished_triangle_morphism₂ _ _ hT hU a b
      (sub_eq_zero.mp h)
    exact ⟨⟨a, f, b, hf, hg, sub_eq_zero.mp h⟩, rfl⟩
  · rintro ⟨f, hf⟩
    rw [← hf]
    exact sub_eq_zero.mpr f.comm₃

end CategoryTheory.Pretriangulated.Triangle
