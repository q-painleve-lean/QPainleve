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

/-- Translation transports a span enlarged by part of an arbitrary vertex. -/
theorem map_translate_vertexSpan_sup_map [AddMonoid G] (a i : G) (S : Set G)
    (C : Submodule R H) :
    (P S ⊔ C.map (ι i)).map (translate d l r a) = P ((a + ·) '' S) ⊔ C.map (ι (a + i)) := by
  have he : translate d l r a ∘ₗ ι i = ι (a + i) :=
    LinearMap.ext (translate_vertex d l r a i)
  rw [Submodule.map_sup, map_translate_vertexSpan, ← Submodule.map_comp, he]

variable {H' K' : Type*} [AddGroup G] [AddCommGroup H'] [Module R H']
    [AddCommGroup K'] [Module R K'] (d' : G) (l' r' : K' →ₗ[R] H')

local notation "V'" => (fun _ : G ↦ H')
local notation "L'" => (fun _ : G ↦ l')
local notation "D'" => (fun _ : G ↦ r')
local notation "Q" => vertexSpan V' id (· + d') L' D'
local notation "ι'" => vertex V' id (· + d') L' D'

/-- For a map intertwining translation by `a`, preservation of enlarged spans
is equivalent before and after the shift. Both sets, vertices and steps may differ. -/
theorem map_vertexSpan_sup_map_le_iff_of_semiconj_translate
    (g : Gluing V id (· + d) L D →ₗ[R] Gluing V' id (· + d') L' D') (a : G)
    (hg : Function.Semiconj g (translate d l r a) (translate d' l' r' a))
    (i i' : G) (S S' : Set G) (C : Submodule R H) (C' : Submodule R H') :
    (P ((a + ·) '' S) ⊔ C.map (ι (a + i))).map g ≤ Q ((a + ·) '' S') ⊔ C'.map (ι' (a + i')) ↔
      (P S ⊔ C.map (ι i)).map g ≤ Q S' ⊔ C'.map (ι' i') := by
  have he : g ∘ₗ translate d l r a = translate d' l' r' a ∘ₗ g := LinearMap.ext hg
  have hi : Function.Injective (translate d' l' r' a) := by
    have h : Function.Injective (translation d' l' r' (Multiplicative.ofAdd a)).val :=
      MulAction.injective (translation d' l' r' (Multiplicative.ofAdd a))
    rwa [translation_apply, toAdd_ofAdd] at h
  rw [← map_translate_vertexSpan_sup_map, ← map_translate_vertexSpan_sup_map,
    ← Submodule.map_comp, he, Submodule.map_comp, Submodule.map_le_map_iff_of_injective hi]

end QPainleve.DirectSum.Gluing
