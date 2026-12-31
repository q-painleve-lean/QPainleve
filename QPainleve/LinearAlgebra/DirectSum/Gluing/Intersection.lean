/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.BaseChange
public import QPainleve.LinearAlgebra.DirectSum.Gluing.RestrictScalars
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Pair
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
    (s t : E → V) (l : ∀ e, K e →ₗ[A] H (s e)) (r : ∀ e, K e →ₗ[A] H (t e))

local notation "P" => vertexSpan H s t l r
local notation "B" => cutSpan H s t l r

section

variable [∀ e, Module R (K e)] [∀ e, IsScalarTower R A (K e)]

local notation "F" => LinearEquiv.baseChange R S _ _ (restrictScalarsEquiv R H s t l r)
local notation "L" => (fun e ↦ LinearMap.restrictScalars R (l e))
local notation "D" => (fun e ↦ LinearMap.restrictScalars R (r e))
local notation "φ" => tensorEquiv S S H s t L D

local notation "T" => (fun i ↦ S ⊗[R] H i)
local notation "L₁" => (fun e ↦ AlgebraTensorModule.lTensor S S (L e))
local notation "D₁" => (fun e ↦ AlgebraTensorModule.lTensor S S (D e))

/-- The vertex span comparison over the coefficient ring. -/
@[simp] theorem map_tensorEquiv_restrictScalars_vertexSpan (U : Set V) :
    (((P U).restrictScalars R).baseChange S).map ((F) ≪≫ₗ (φ)).toLinearMap =
      vertexSpan T s t L₁ D₁ U := by
  change Submodule.map ((φ).toLinearMap.comp
    ((restrictScalarsEquiv R H s t l r).toLinearMap.baseChange S)) _ = _
  rw [Submodule.map_comp, ← baseChange_map, map_restrictScalarsEquiv_vertexSpan,
    map_tensorEquiv_vertexSpan]

local notation "C" => (F) ≪≫ₗ (φ)

/-- Crossing edges extend to the crossing edges of the new presentation. -/
@[simp] theorem map_tensorEquiv_restrictScalars_cutSpan (U : Set V) :
    (((B U).restrictScalars R).baseChange S).map (C).toLinearMap =
      cutSpan T s t L₁ D₁ U := by
  change Submodule.map ((φ).toLinearMap.comp
    ((restrictScalarsEquiv R H s t l r).toLinearMap.baseChange S)) _ = _
  rw [Submodule.map_comp, ← baseChange_map, map_restrictScalarsEquiv_cutSpan,
    map_tensorEquiv_cutSpan]

end

/-- The extended sides still intersect precisely in the extended cut. -/
theorem baseChange_vertexSpan_inf_vertexSpan_compl (U : Set V) :
    ((P U).restrictScalars R).baseChange S ⊓ ((P Uᶜ).restrictScalars R).baseChange S =
      ((B U).restrictScalars R).baseChange S := by
  rw [← baseChange_inf_of_sup_eq_top, ← restrictScalars_inf, vertexSpan_inf_vertexSpan_compl]
  rw [← restrictScalars_sup, ← vertexSpan_union, union_compl_self, vertexSpan_univ,
    restrictScalars_top]

/-- It suffices that the crossing edges factor through the overlap
after extension of coefficients. -/
theorem baseChange_vertexSpan_inf_vertexSpan_of_cutSpan_le (U Z : Set V)
    (h : ((B U).restrictScalars R).baseChange S ≤
      ((P (U ∩ Z)).restrictScalars R).baseChange S) :
    ((P U).restrictScalars R).baseChange S ⊓ ((P Z).restrictScalars R).baseChange S =
      ((P (U ∩ Z)).restrictScalars R).baseChange S := by
  have hm : Monotone (fun U ↦ ((P U).restrictScalars R).baseChange S) :=
    fun _ _ he ↦ baseChange_mono S (restrictScalars_mono R (vertexSpan_mono H s t l r he))
  refine le_antisymm ?_ (le_inf (hm Set.inter_subset_left) (hm Set.inter_subset_right))
  have ht := hm (show Z ⊆ (U ∩ Z) ∪ Uᶜ by grind)
  dsimp only at ht
  rw [vertexSpan_union, restrictScalars_sup, baseChange_sup] at ht
  refine (inf_le_inf_left _ ht).trans ?_
  rw [inf_comm, sup_inf_assoc_of_le _ (hm Set.inter_subset_left),
    inf_comm (((P Uᶜ).restrictScalars R).baseChange S),
    baseChange_vertexSpan_inf_vertexSpan_compl, sup_eq_left.mpr h]

end

section

variable {V E : Type*} [LinearOrder V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
    [∀ i, Module R (H i)] [∀ i, IsScalarTower R A (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module A (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[A] H (s e)) (r : ∀ e, K e →ₗ[A] H (t e))
    (h : ∀ e, s e ⩿ t e)

local notation "P" => vertexSpan H s t l r
include h

/-- Opposite tails still recover the full interval after extending coefficients. -/
theorem baseChange_vertexSpan_Iic_inf_Ici {a b : V} (hab : a ≤ b) :
    ((P (Iic b)).restrictScalars R).baseChange S ⊓ ((P (Ici a)).restrictScalars R).baseChange S =
      ((P (Icc a b)).restrictScalars R).baseChange S := by
  rw [← baseChange_inf_of_sup_eq_top, ← restrictScalars_inf, vertexSpan_Iic_inf_Ici H s t l r h hab]
  rw [← restrictScalars_sup, ← vertexSpan_union, Iic_union_Ici_of_le hab, vertexSpan_univ,
    restrictScalars_top]

/-- Overlapping intervals meet along the extended overlap. -/
theorem baseChange_vertexSpan_Icc_inf_Icc {a b c d : V} (hab : a ⊔ c ≤ b ⊓ d) :
    ((P (Icc a b)).restrictScalars R).baseChange S ⊓
      ((P (Icc c d)).restrictScalars R).baseChange S =
        ((P (Icc (a ⊔ c) (b ⊓ d))).restrictScalars R).baseChange S := by
  have hm : Monotone (fun U ↦ ((P U).restrictScalars R).baseChange S) :=
    fun _ _ he ↦ baseChange_mono S (restrictScalars_mono R (vertexSpan_mono H s t l r he))
  have hu : Monotone (fun i ↦ ((P (Iic i)).restrictScalars R).baseChange S) :=
    fun _ _ he ↦ hm (Iic_subset_Iic.mpr he)
  have hv : Antitone (fun i ↦ ((P (Ici i)).restrictScalars R).baseChange S) :=
    fun _ _ he ↦ hm (Ici_subset_Ici.mpr he)
  have h₁ : a ≤ b := le_sup_left.trans (hab.trans inf_le_left)
  have h₂ : c ≤ d := le_sup_right.trans (hab.trans inf_le_right)
  rw [← baseChange_vertexSpan_Iic_inf_Ici S H s t l r h h₁,
    ← baseChange_vertexSpan_Iic_inf_Ici S H s t l r h h₂,
    ← baseChange_vertexSpan_Iic_inf_Ici S H s t l r h hab, inf_inf_inf_comm,
    hu.map_inf, hv.map_sup]

end

variable (H : ℤ → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
    [∀ i, Module R (H i)] [∀ i, IsScalarTower R A (H i)]
    {K : ℤ → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module A (K i)]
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
    ext j; simp, vertexSpan_Iic_inf_Ici_add_one] at hc
  have hm : Monotone (fun N : Submodule A (Gluing H _root_.id (· + 1) l r) ↦
      (N.restrictScalars R).baseChange S) :=
    fun _ _ h ↦ baseChange_mono S (restrictScalars_mono R h)
  have he := (vertexSpan_inf_vertexSpan_eq_range_edge H l r hu hz hi hj).ge
  have hp := hm.comp (vertexSpan_mono H _root_.id (· + 1) l r)
  exact le_antisymm ((inf_le_inf (hp hu) (hp hz)).trans_eq hc)
    (le_inf (hm (he.trans inf_le_left)) (hm (he.trans inf_le_right)))

end QPainleve.DirectSum.Gluing
