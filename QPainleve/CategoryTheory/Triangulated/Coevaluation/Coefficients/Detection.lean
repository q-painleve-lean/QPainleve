/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.Basic
public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Testing arrows and degrees using coefficient complexes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u v w

namespace CategoryTheory

section

variable (k : Type u) [CommRing k] {C : Type*} [Category.{v} C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] (E : C) (d : ℤ)
    [HasDerivedCategory.{w} (ModuleCat.{max u v} k)]

local notation "V" => coevaluationCoefficients k E d

private theorem isIso_homology_coevaluationCoefficients_map_iff_bijective_dualMap
    {X Y : C} (f : X ⟶ Y) (i : ℤ) :
    IsIso ((homologyFunctor _ i).map ((V).map f)) ↔
      Function.Bijective (Linear.leftComp k (E⟦d - i⟧) f).dualMap := by
  rw [← isIso_comp_right_iff _ (coevaluationCoefficientsHomologyIso k E d Y i).hom,
    coevaluationCoefficientsHomologyIso_hom_naturality, isIso_comp_left_iff,
    ConcreteCategory.isIso_iff_bijective]
  rfl

/-- A bijection on maps into all shifts induces an isomorphism of coefficients
over any commutative ring. The converse over a field uses faithfulness of duality. -/
theorem isIso_coevaluationCoefficients_map_of_bijective_precomp {X Y : C} (f : X ⟶ Y)
    (h : ∀ n : ℤ, Function.Bijective (fun b : Y ⟶ E⟦n⟧ ↦ f ≫ b)) :
    IsIso ((V).map f) := by
  rw [DerivedCategory.isIso_iff]
  intro i
  rw [isIso_homology_coevaluationCoefficients_map_iff_bijective_dualMap]
  exact (LinearEquiv.ofBijective (Linear.leftComp k (E⟦d - i⟧) f) (h _)).dualMap.bijective

variable (X : C)

theorem isZero_homology_coevaluationCoefficients_iff (i : ℤ)
    [Module.Projective k (X ⟶ E⟦d - i⟧)] :
    IsZero ((homologyFunctor _ i).obj ((V).obj X)) ↔ Subsingleton (X ⟶ E⟦d - i⟧) := by
  rw [ModuleCat.isZero_iff_subsingleton,
    (coevaluationCoefficientsHomologyIso k E d X i).toLinearEquiv.toEquiv.subsingleton_congr]
  exact Module.subsingleton_dual_iff k

variable [∀ n : ℤ, Module.Projective k (X ⟶ E⟦n⟧)]

/-- Zero coefficients detect left orthogonality in all degrees. -/
theorem isZero_coevaluationCoefficients_iff :
    IsZero ((V).obj X) ↔ ∀ n : ℤ, Subsingleton (X ⟶ E⟦n⟧) := by
  simp only [isZero_iff_forall_isZero_homologyFunctor_obj,
    isZero_homology_coevaluationCoefficients_iff]
  exact (Equiv.subLeft d).surjective.forall (p := fun n ↦ Subsingleton (X ⟶ E⟦n⟧)) |>.symm

/-- The lower cohomological bound reads as an upper bound on the shifts of E. -/
theorem isGE_coevaluationCoefficients_iff (a : ℤ) :
    ((V).obj X).IsGE a ↔ ∀ n > d - a, Subsingleton (X ⟶ E⟦n⟧) := by
  simp only [isGE_iff, isZero_homology_coevaluationCoefficients_iff]
  rw [(Equiv.subLeft d).surjective.forall (p := fun n ↦ d - a < n → Subsingleton (X ⟶ E⟦n⟧))]
  exact forall_congr' fun i ↦ imp_congr_left (by simp)

theorem isLE_coevaluationCoefficients_iff (b : ℤ) :
    ((V).obj X).IsLE b ↔ ∀ n < d - b, Subsingleton (X ⟶ E⟦n⟧) := by
  simp only [isLE_iff, isZero_homology_coevaluationCoefficients_iff]
  rw [(Equiv.subLeft d).surjective.forall (p := fun n ↦ n < d - b → Subsingleton (X ⟶ E⟦n⟧))]
  exact forall_congr' fun i ↦ imp_congr_left (by simp)

end

variable (k : Type u) [Field k] {C : Type*} [Category.{v} C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] (E : C) (d : ℤ)
    [HasDerivedCategory.{w} (ModuleCat.{max u v} k)]

local notation "V" => coevaluationCoefficients k E d

variable {X Y : C} (f : X ⟶ Y)

theorem isIso_homology_coevaluationCoefficients_map_iff (i : ℤ) :
    IsIso ((homologyFunctor _ i).map ((V).map f)) ↔
      Function.Bijective (fun b : Y ⟶ E⟦d - i⟧ ↦ f ≫ b) := by
  rw [isIso_homology_coevaluationCoefficients_map_iff_bijective_dualMap]
  exact LinearMap.dualMap_bijective_iff

/-- A morphism gives an isomorphism of coefficient complexes exactly when
precomposition induces a bijection on maps to every shift of E. -/
theorem isIso_coevaluationCoefficients_map_iff :
    IsIso ((V).map f) ↔ ∀ n : ℤ, Function.Bijective (fun b : Y ⟶ E⟦n⟧ ↦ f ≫ b) := by
  rw [DerivedCategory.isIso_iff]
  simp only [isIso_homology_coevaluationCoefficients_map_iff]
  exact (Equiv.subLeft d).surjective.forall
    (p := fun n ↦ Function.Bijective (fun b : Y ⟶ E⟦n⟧ ↦ f ≫ b)) |>.symm

end CategoryTheory
