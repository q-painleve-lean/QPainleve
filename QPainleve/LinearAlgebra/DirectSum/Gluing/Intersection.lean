/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.BaseChange
public import QPainleve.LinearAlgebra.DirectSum.Gluing.RestrictScalars
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import QPainleve.LinearAlgebra.DirectSum.Gluing.Interval
import QPainleve.LinearAlgebra.DirectSum.Gluing.Integer

/-!
# Intersections in a gluing after changing the coefficient ring

Keep the original presentation linear over an auxiliary ring A, but
extend scalars along R → S. A need not be commutative. The intersection
formulas concern images in the new ambient module, so they require
neither flatness nor injectivity of the edge maps.
-/

public noncomputable section

open Set LinearMap Submodule TensorProduct

namespace QPainleve.DirectSum.Gluing

variable {R : Type*} [CommRing R] (S : Type*) [Ring S] [Algebra R S]
    {A : Type*} [Ring A] [SMul R A]

section

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
    [∀ i, Module R (H i)] [∀ i, IsScalarTower R A (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module A (K e)]
    [∀ e, Module R (K e)] [∀ e, IsScalarTower R A (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[A] H (s e)) (r : ∀ e, K e →ₗ[A] H (t e))

local notation "P" => vertexSpan H s t l r
local notation "F" => LinearEquiv.baseChange R S _ _ (restrictScalarsEquiv R H s t l r)
local notation "L" => (fun e ↦ LinearMap.restrictScalars R (l e))
local notation "D" => (fun e ↦ LinearMap.restrictScalars R (r e))
local notation "φ" => baseChangeEquiv S H s t L D

local notation "T" => (fun i ↦ S ⊗[R] H i)
local notation "L₁" => (fun e ↦ LinearMap.baseChange S (L e))
local notation "D₁" => (fun e ↦ LinearMap.baseChange S (D e))

/-- The vertex span comparison over the coefficient ring. -/
theorem map_baseChangeEquiv_restrictScalars_vertexSpan (U : Set V) :
    (((P U).restrictScalars R).baseChange S).map ((F) ≪≫ₗ (φ)).toLinearMap =
      vertexSpan T s t L₁ D₁ U := by
  change Submodule.map ((φ).toLinearMap.comp
    ((restrictScalarsEquiv R H s t l r).toLinearMap.baseChange S)) _ = _
  rw [Submodule.map_comp, ← baseChange_map, map_restrictScalarsEquiv_vertexSpan,
    map_baseChangeEquiv_vertexSpan]

local notation "B" => cutSpan H s t l r
local notation "C" => (F) ≪≫ₗ (φ)

/-- Crossing edges extend to the crossing edges of the new presentation. -/
theorem map_baseChangeEquiv_restrictScalars_cutSpan (U : Set V) :
    (((B U).restrictScalars R).baseChange S).map (C).toLinearMap =
      cutSpan T s t L₁ D₁ U := by
  change Submodule.map ((φ).toLinearMap.comp
    ((restrictScalarsEquiv R H s t l r).toLinearMap.baseChange S)) _ = _
  rw [Submodule.map_comp, ← baseChange_map, map_restrictScalarsEquiv_cutSpan,
    map_baseChangeEquiv_cutSpan]

/-- The extended sides still intersect precisely in the extended cut. -/
theorem baseChange_vertexSpan_inf_vertexSpan_compl (U : Set V) :
    ((P U).restrictScalars R).baseChange S ⊓ ((P Uᶜ).restrictScalars R).baseChange S =
      ((B U).restrictScalars R).baseChange S := by
  apply map_injective_of_injective (C).injective
  rw [Submodule.map_inf _ (C).injective, map_baseChangeEquiv_restrictScalars_vertexSpan,
    map_baseChangeEquiv_restrictScalars_vertexSpan, map_baseChangeEquiv_restrictScalars_cutSpan,
    vertexSpan_inf_vertexSpan_compl]

/-- It suffices that the crossing edges factor through the overlap
after extension of coefficients. -/
theorem baseChange_vertexSpan_inf_of_cutSpan_le (U Z : Set V)
    (h : ((B U).restrictScalars R).baseChange S ≤
      ((P (U ∩ Z)).restrictScalars R).baseChange S) :
    ((P U).restrictScalars R).baseChange S ⊓ ((P Z).restrictScalars R).baseChange S =
      ((P (U ∩ Z)).restrictScalars R).baseChange S := by
  have he := map_mono (f := (C).toLinearMap) h
  rw [map_baseChangeEquiv_restrictScalars_cutSpan,
    map_baseChangeEquiv_restrictScalars_vertexSpan] at he
  apply map_injective_of_injective (C).injective
  simp only [Submodule.map_inf _ (C).injective, map_baseChangeEquiv_restrictScalars_vertexSpan]
  exact vertexSpan_inf_vertexSpan_of_cutSpan_le _ _ _ _ _ U Z he

end

section

variable {V E : Type*} [LinearOrder V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
    [∀ i, Module R (H i)] [∀ i, IsScalarTower R A (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module A (K e)]
    [∀ e, Module R (K e)] [∀ e, IsScalarTower R A (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[A] H (s e)) (r : ∀ e, K e →ₗ[A] H (t e))
    (h : ∀ e, s e ⩿ t e)

local notation "P" => vertexSpan H s t l r
local notation "F" => LinearEquiv.baseChange R S _ _ (restrictScalarsEquiv R H s t l r)
local notation "L" => (fun e ↦ LinearMap.restrictScalars R (l e))
local notation "D" => (fun e ↦ LinearMap.restrictScalars R (r e))
local notation "φ" => baseChangeEquiv S H s t L D

include h

/-- Opposite tails still recover the full interval after extending coefficients. -/
theorem baseChange_vertexSpan_Iic_inf_Ici {a b : V} (hab : a ≤ b) :
    ((P (Iic b)).restrictScalars R).baseChange S ⊓ ((P (Ici a)).restrictScalars R).baseChange S =
      ((P (Icc a b)).restrictScalars R).baseChange S := by
  apply map_injective_of_injective ((F) ≪≫ₗ (φ)).injective
  simp only [Submodule.map_inf _ ((F) ≪≫ₗ (φ)).injective,
    map_baseChangeEquiv_restrictScalars_vertexSpan]
  exact vertexSpan_Iic_inf_Ici _ _ _ _ _ h hab

/-- Overlapping intervals meet along the extended overlap. -/
theorem baseChange_vertexSpan_Icc_inf_Icc {a b c d : V} (hab : a ⊔ c ≤ b ⊓ d) :
    ((P (Icc a b)).restrictScalars R).baseChange S ⊓
      ((P (Icc c d)).restrictScalars R).baseChange S =
        ((P (Icc (a ⊔ c) (b ⊓ d))).restrictScalars R).baseChange S := by
  apply map_injective_of_injective ((F) ≪≫ₗ (φ)).injective
  simp only [Submodule.map_inf _ ((F) ≪≫ₗ (φ)).injective,
    map_baseChangeEquiv_restrictScalars_vertexSpan]
  exact vertexSpan_Icc_inf_Icc _ _ _ _ _ h hab

end

variable (H : ℤ → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
    [∀ i, Module R (H i)] [∀ i, IsScalarTower R A (H i)]
    {K : ℤ → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module A (K i)]
    [∀ i, Module R (K i)] [∀ i, IsScalarTower R A (K i)]
    (l : ∀ i, K i →ₗ[A] H i) (r : ∀ i, K i →ₗ[A] H (i + 1))

local notation "P" => vertexSpan H _root_.id (· + 1) l r

/-- Separated sets of vertices containing adjacent endpoints recover
the image of their common edge after every extension of coefficients. -/
theorem baseChange_vertexSpan_inf_vertexSpan_eq_range_edge {i : ℤ} {U Z : Set ℤ}
    (hu : U ⊆ Iic i) (hz : Z ⊆ Ici (i + 1)) (hi : i ∈ U) (hj : i + 1 ∈ Z) :
    ((P U).restrictScalars R).baseChange S ⊓ ((P Z).restrictScalars R).baseChange S =
      ((edge H _root_.id (· + 1) l r i).range.restrictScalars R).baseChange S := by
  have hc := baseChange_vertexSpan_inf_vertexSpan_compl (R := R) S H _root_.id (· + 1) l r (Iic i)
  rw [← vertexSpan_inf_vertexSpan_compl, show (Iic i)ᶜ = Ici (i + 1) by
    ext j; simp [Int.add_one_le_iff], vertexSpan_Iic_inf_Ici_add_one] at hc
  have hm : Monotone (fun N : Submodule A (Gluing H _root_.id (· + 1) l r) ↦
      (N.restrictScalars R).baseChange S) :=
    fun _ _ h ↦ baseChange_mono S (restrictScalars_mono R h)
  have he := (vertexSpan_inf_vertexSpan_eq_range_edge H l r hu hz hi hj).ge
  have hp := hm.comp (vertexSpan_mono H _root_.id (· + 1) l r)
  exact le_antisymm ((inf_le_inf (hp hu) (hp hz)).trans_eq hc)
    (le_inf (hm (he.trans inf_le_left)) (hm (he.trans inf_le_right)))

end QPainleve.DirectSum.Gluing
