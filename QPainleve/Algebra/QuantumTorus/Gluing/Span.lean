/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Operators
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Translation.Span

/-! # The coordinate preserves vertex spans and the shift translates their supports -/

public noncomputable section

open Module QPainleve.DirectSum QPainleve.DirectSum.Gluing
open QPainleve QPainleve.IntegralTorus

namespace Units

variable {R H K : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] (q : Rˣ) (l r : K →ₗ[R] H)

local notation "V" => (fun _ : ℤ ↦ H)
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "ι" => vertex V id (· + 1) L D
local notation "P" => vertexSpan V id (· + 1) L D

/-- Surjectivity on the original vertex suffices for equality on each span.
In particular the coordinate of the torus preserves both half-line filtrations. -/
theorem map_gluingCoordinate_vertexSpan (X : End R H) {Y : End R K}
    (hl : ∀ x, X (l x) = l (Y x)) (hr : ∀ x, X (r x) = (q : R) • r (Y x))
    (hx : Function.Surjective X) (S : Set ℤ) :
    (P S).map (gluingCoordinate q l r X hl hr) = P S := by
  have he (i : ℤ) : (gluingCoordinate q l r X hl hr).comp (ι i) =
      (ι i).comp (((q ^ (-i) : Rˣ) : R) • X) := by
    ext x
    rw [LinearMap.comp_apply, gluingCoordinate_vertex, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul]
  have hs (i : ℤ) : (((q ^ (-i) : Rˣ) : R) • X).range = ⊤ :=
    LinearMap.range_eq_top.mpr ((MulAction.surjective (β := H) (q ^ (-i))).comp hx)
  simp only [vertexSpan_def, Submodule.map_iSup, ← LinearMap.range_comp, he,
    LinearMap.range_comp_of_range_eq_top _ (hs _)]

variable (U : (End R H)ˣ) {B : (End R K)ˣ}
    (hu : ∀ x, U.val (l x) = l (B.val x))
    (hv : ∀ x, U.val (r x) = (q : R) • r (B.val x))

local notation "p" => gluingOperators q l r U hu hv

/-- Each power of the shift transports all spans, including the two half-lines. -/
theorem map_gluingOperators_F_zpow_vertexSpan (a : ℤ) (S : Set ℤ) :
    (P S).map ((p).F ^ a).val = P ((a + ·) '' S) := by
  have hF : (p).F = translation (1 : ℤ) l r (Multiplicative.ofAdd 1) :=
    Units.ext ((gluingOperators_F_val q l r U hu hv).trans
      (translation_apply _ _ _ (Multiplicative.ofAdd 1)).symm)
  rw [hF, ← map_zpow, translation_apply, toAdd_zpow,
    toAdd_ofAdd, zsmul_eq_mul, mul_one, Int.cast_id, map_translate_vertexSpan]

end Units
