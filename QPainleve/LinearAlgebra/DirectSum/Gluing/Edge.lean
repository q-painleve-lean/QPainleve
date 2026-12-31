/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Basic
public import QPainleve.LinearAlgebra.DirectSum.Cokernel

/-!
# Changing the edge modules of a gluing

Precomposing both endpoint maps with a family of maps imposes fewer
relations. The map back to the original gluing is onto. Its kernel is
the direct sum of the edge cokernels modulo the residues of cycles in
the original system.
-/

public noncomputable section

open scoped DirectSum
open LinearMap
open _root_.DirectSum

namespace QPainleve.DirectSum

variable {R : Type*} [Ring R] {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    {J : E → Type*} [∀ e, AddCommGroup (J e)] [∀ e, Module R (J e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))
    (f : ∀ e, J e →ₗ[R] K e)

local notation "L" => (fun e ↦ LinearMap.comp (l e) (f e))
local notation "D" => (fun e ↦ LinearMap.comp (r e) (f e))
local notation "δ" => gluingBoundary H s t l r
local notation "β" => gluingBoundary H s t L D

/-- Precomposition at the edges precomposes the boundary with the direct sum. -/
theorem gluingBoundary_comp_lmap : (δ).comp (lmap f) = β := by
  apply _root_.DirectSum.linearMap_ext R
  intro e
  ext x : 1
  simp only [comp_apply, lmap_lof, gluingBoundary_lof]

namespace Gluing

theorem range_gluingBoundary_comp_le :
    (β).range ≤ (δ).range := by
  rw [← gluingBoundary_comp_lmap]
  exact range_comp_le_range _ _

/-- Impose the remaining edge relations, leaving the vertex modules fixed. -/
def edgeFactor : Gluing H s t L D →ₗ[R] Gluing H s t l r :=
  Submodule.factor (range_gluingBoundary_comp_le H s t l r f)

local notation "π" => edgeFactor H s t l r f
local notation "v" => vertex H s t L D
local notation "Q" => (fun e ↦ K e ⧸ LinearMap.range (f e))

@[simp] theorem edgeFactor_vertex (i : V) (x : H i) :
    π (v i x) = vertex H s t l r i x := by
  rw [← mkQ_lof, edgeFactor, Submodule.factor_mk, mkQ_lof]

theorem surjective_edgeFactor : Function.Surjective (π) :=
  Submodule.factor_surjective (range_gluingBoundary_comp_le H s t l r f)

local notation "P₀" => (fun e ↦ Submodule.mkQ (LinearMap.range (f e)))
local notation "Z" => Submodule.map (lmap P₀) (ker (δ))

/-- The only dependencies among the missing edge classes are residues of cycles. -/
def quotientCokerEquivKerEdgeFactor : ((⨁ e, Q e) ⧸ (Z)) ≃ₗ[R] ker (π) :=
  quotientCokerLmapEquivKerFactor f (g := δ) (p := (β).range) (by rw [gluingBoundary_comp_lmap])

@[simp] theorem coe_quotientCokerEquivKerEdgeFactor_mk_lmap (x : ⨁ e, K e) :
    (quotientCokerEquivKerEdgeFactor H s t l r f (Submodule.Quotient.mk (lmap P₀ x))).val =
      Submodule.Quotient.mk ((δ) x) :=
  coe_quotientCokerLmapEquivKerFactor_mk_lmap f (g := δ) (p := (β).range)
    (by rw [gluingBoundary_comp_lmap]) x

@[simp] theorem coe_quotientCokerEquivKerEdgeFactor_mk_lof_mk (e : E) (x : K e) :
    (quotientCokerEquivKerEdgeFactor H s t l r f
      (Submodule.Quotient.mk (lof R E Q e (Submodule.Quotient.mk x)))).val =
      v (s e) (l e x) - v (t e) (r e x) := by
  have he := coe_quotientCokerEquivKerEdgeFactor_mk_lmap H s t l r f (lof R E K e x)
  rw [lmap_lof, Submodule.mkQ_apply, gluingBoundary_lof] at he
  refine he.trans ?_
  rw [← Submodule.mkQ_apply, map_sub, mkQ_lof, mkQ_lof]

/-- Injectivity requires precisely that every edge residue family lift to a cycle. -/
theorem injective_edgeFactor_iff_map_ker_eq_top :
    Function.Injective (π) ↔ (Z) = ⊤ := by
  rw [← ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    ← (quotientCokerEquivKerEdgeFactor H s t l r f).toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff]

variable (h : ker (gluingBoundary H s t l r) ≤ range (lmap f))

/-- Each missing edge class contributes an independent element of the kernel. -/
def cokerEquivKerEdgeFactor : (⨁ e, Q e) ≃ₗ[R] ker (π) :=
  (Submodule.quotEquivOfEqBot (p := Z) (by
    rw [← le_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]
    rw [(exact_lmap_iff.mpr (fun e ↦ exact_map_mkQ_range (f e))).linearMap_ker_eq]
    exact h)).symm.trans (quotientCokerEquivKerEdgeFactor H s t l r f)

@[simp] theorem coe_cokerEquivKerEdgeFactor_lof_mk (e : E) (x : K e) :
    (cokerEquivKerEdgeFactor H s t l r f h (lof R E Q e (Submodule.Quotient.mk x))).val =
      v (s e) (l e x) - v (t e) (r e x) := by
  rw [cokerEquivKerEdgeFactor, LinearEquiv.trans_apply, Submodule.quotEquivOfEqBot_symm_apply,
    coe_quotientCokerEquivKerEdgeFactor_mk_lof_mk]

include h

/-- The two copies of an edge element still agree precisely when the element
comes from the new edge module. -/
theorem vertex_left_eq_vertex_right_iff_mem_range (e : E) (x : K e) :
    v (s e) (l e x) = v (t e) (r e x) ↔ x ∈ LinearMap.range (f e) := by
  rw [← sub_eq_zero, ← coe_cokerEquivKerEdgeFactor_lof_mk H s t l r f h,
    Submodule.coe_eq_zero, map_eq_zero_iff _ (cokerEquivKerEdgeFactor H s t l r f h).injective,
    map_eq_zero_iff (lof R E Q e) (of_injective e), Submodule.Quotient.mk_eq_zero]

/-- If every cycle lifts, the comparison is injective exactly
when every edge map is onto. -/
theorem injective_edgeFactor_iff :
    Function.Injective (π) ↔ ∀ e, Function.Surjective (f e) := by
  constructor
  · intro hi e x
    apply (vertex_left_eq_vertex_right_iff_mem_range H s t l r f h e x).mp
    apply hi
    rw [edgeFactor_vertex, edgeFactor_vertex, vertex_left_eq_vertex_right]
  · intro hf
    have hr : (β).range = (δ).range := by
      rw [← gluingBoundary_comp_lmap, range_comp,
        range_eq_top.mpr ((lmap_surjective f).mpr hf), Submodule.map_top]
    exact (Submodule.quotEquivOfEq _ _ hr).injective

end Gluing

end QPainleve.DirectSum
