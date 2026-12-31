/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Translation.Basic
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Cut

/-! # Transporting spans of vertices under translation -/

public noncomputable section

open Set

namespace QPainleve.DirectSum.Gluing

variable {R G H K : Type*} [Ring R] [DecidableEq G]
    [AddCommGroup H] [Module R H] [AddCommGroup K] [Module R K]
    (d : G) (l r : K →ₗ[R] H)

local notation "V" => (fun _ : G ↦ H)
local notation "L" => (fun _ : G ↦ l)
local notation "D" => (fun _ : G ↦ r)
local notation "P" => vertexSpan V id (· + d) L D
local notation "ι" => vertex V id (· + d) L D

/-- Translation carries spans to spans of the translated index sets. -/
theorem map_translate_vertexSpan [AddMonoid G] (a : G) (S : Set G) :
    (P S).map (translate d l r a) = P ((a + ·) '' S) := by
  have he (i : G) : (translate d l r a).comp (ι i) = ι (a + i) :=
    LinearMap.ext (translate_vertex d l r a i)
  simp only [vertexSpan_def, Submodule.map_iSup, ← LinearMap.range_comp, he, iSup_image]

end QPainleve.DirectSum.Gluing
