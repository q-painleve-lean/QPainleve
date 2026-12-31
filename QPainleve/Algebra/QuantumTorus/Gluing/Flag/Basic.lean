/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Operators
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Integer
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Comap
import QPainleve.LinearAlgebra.DirectSum.Gluing.SpanMap
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rescale

/-! # Flags on the two cuts of a gluing

Adding the vertex at index `i` to a half-line contributes the quotient
by the corresponding edge image, provided that image contains the
vertex kernel. Every stage in a refinement contributes its vertex
image modulo the same half-line. The coordinate rescales the graded
values by `q ^ (-i)`.
-/

public noncomputable section

open Set Module Submodule QPainleve.DirectSum QPainleve.DirectSum.Gluing

namespace Units

variable {R H K : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] (q : Rˣ) (l r : K →ₗ[R] H)
    (X : End R H) {Y : End R K}
    (hl : ∀ x, X (l x) = l (Y x))
    (hr : ∀ x, X (r x) = (q : R) • r (Y x))
    {n : ℕ} (c : Fin n → R) (d : Fin n → ℕ)

local notation "V" => (fun _ : ℤ ↦ H)
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "ι" => vertex V id (· + 1) L D
local notation "P" => vertexSpan V id (· + 1) L D
local notation "X₀" => gluingCoordinate q l r X hl hr

local notation "values" i => (fun k ↦ ((q ^ (-(i : ℤ)) : Rˣ) : R) * c k)

private def gluingFlagEquiv (i : ℤ) (S T : Set ℤ) (hT : insert i S = T)
    {A : Submodule R H} (ha : (P S).comap (ι i) = A) :
    {F // IsScalarFlag X c d A ⊤ F} ≃ {G // IsScalarFlag (X₀) (values i) d (P S) (P T) G} := by
  refine (Equiv.subtypeEquivRight (fun _ ↦ (isScalarFlag_smul_iff (q ^ (-i))).symm)).trans
    (LinearMap.scalarFlagSupMapEquiv (ι i) le_top ha ?_ ?_ ?_ _ d)
  · rw [← hT, vertexSpan_insert, Submodule.map_top]
  · refine map_le_iff_le_comap.mp ((X₀).map_vertexSpan_le S fun j _ x ↦ ?_)
    rw [gluingCoordinate_vertex]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  · intro x _
    rw [gluingCoordinate_vertex, LinearMap.smul_apply, map_smul, sub_self]
    exact zero_mem _

variable (i : ℤ)

section Positive

/-- Refine the positive cut by a flag above the left leg in the original vertex. -/
def gluingIciFlagEquiv (hk : (ι i).ker ≤ l.range) :
    {F // IsScalarFlag X c d l.range ⊤ F} ≃
      {G // IsScalarFlag (X₀) (values i) d (P (Ici (i + 1))) (P (Ici i)) G} :=
  gluingFlagEquiv q l r X hl hr c d i (Ici (i + 1)) (Ici i)
    (by rw [show i + 1 = Order.succ i from rfl, Ici_succ_eq_Ioi, insert_Ioi])
    (by rw [comap_vertexSpan_right V L D (Set.Subset.refl _) self_mem_Ici, sup_eq_left.mpr hk])

@[simp] theorem gluingIciFlagEquiv_apply (hk : (ι i).ker ≤ l.range)
    (F : {F // IsScalarFlag X c d l.range ⊤ F}) :
    (gluingIciFlagEquiv q l r X hl hr c d i hk F).val =
      fun j ↦ P (Ici (i + 1)) ⊔ (F.val j).map (ι i) := by
  funext j
  simp [gluingIciFlagEquiv, gluingFlagEquiv]

@[simp] theorem gluingIciFlagEquiv_symm_apply (hk : (ι i).ker ≤ l.range)
    (G : {G // IsScalarFlag (X₀) (values i) d (P (Ici (i + 1))) (P (Ici i)) G}) :
    ((gluingIciFlagEquiv q l r X hl hr c d i hk).symm G).val =
      fun j ↦ (G.val j).comap (ι i) := by
  funext j
  simp [gluingIciFlagEquiv, gluingFlagEquiv]

end Positive

section Negative

/-- Refine the negative cut by a flag above the right leg. Thus a value
`q * ξ` in the original vertex gives the value `ξ` on the shoulder at index one. -/
def gluingIicFlagEquiv (hk : (ι i).ker ≤ r.range) :
    {F // IsScalarFlag X c d r.range ⊤ F} ≃
      {G // IsScalarFlag (X₀) (values i) d (P (Iic (i - 1))) (P (Iic i)) G} :=
  gluingFlagEquiv q l r X hl hr c d i (Iic (i - 1)) (Iic i)
    (by rw [show i - 1 = Order.pred i from rfl, Iic_pred_eq_Iio, insert_Iio])
    (by
      have he := comap_vertexSpan_left V L D (i := i - 1) (Set.Subset.refl _) self_mem_Iic
      rw [sub_add_cancel] at he
      exact he.trans (sup_eq_left.mpr hk))

@[simp] theorem gluingIicFlagEquiv_apply (hk : (ι i).ker ≤ r.range)
    (F : {F // IsScalarFlag X c d r.range ⊤ F}) :
    (gluingIicFlagEquiv q l r X hl hr c d i hk F).val =
      fun j ↦ P (Iic (i - 1)) ⊔ (F.val j).map (ι i) := by
  funext j
  simp [gluingIicFlagEquiv, gluingFlagEquiv]

@[simp] theorem gluingIicFlagEquiv_symm_apply (hk : (ι i).ker ≤ r.range)
    (G : {G // IsScalarFlag (X₀) (values i) d (P (Iic (i - 1))) (P (Iic i)) G}) :
    ((gluingIicFlagEquiv q l r X hl hr c d i hk).symm G).val =
      fun j ↦ (G.val j).comap (ι i) := by
  funext j
  simp [gluingIicFlagEquiv, gluingFlagEquiv]

end Negative

end Units
