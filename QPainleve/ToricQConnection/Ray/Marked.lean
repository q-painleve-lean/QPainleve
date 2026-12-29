/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Quotient
public import QPainleve.ToricQConnection.Exceptional.Chain.Restriction

/-! # Tangential coordinates on subrays and quotient rays

The base map to the torus intertwines the tangential coordinate. The same
then holds at every intermediate vertex. In particular the torus image
of a backward arrow is given by the coordinate minus the corresponding
marked value, even if the two operators have that value as an eigenvalue.
-/

public section

open LinearMap Module Submodule

namespace QPainleve.ToricQConnection.LocalizedRay

section Restrict

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] (D : LocalizedRay K R W)

variable {t : Fin D.length → K}
    (B : BoundaryChain t (fun j ↦ ↥(D.vertex j))) (he : B.forward = D.edge)
    {z : End K W} (hz : D.toTorus ∘ₗ B.coordinate 0 = z ∘ₗ D.toTorus)

include he hz

/-- The tangential coordinate acts on all vertices through the same
operator on torus values. -/
theorem vertexToTorus_coordinate (j : Fin (D.length + 1)) (x : D.vertex j) :
    D.vertexToTorus j (B.coordinate j x) = z (D.vertexToTorus j x) := by
  induction j using Fin.induction with
  | zero =>
    rw [vertexToTorus_zero]
    exact DFunLike.congr_fun hz x
  | succ i ih =>
    rw [vertexToTorus_succ, ← he, comp_apply, comp_apply,
      ← comp_apply (B.forward i) (B.coordinate _),
      ← comp_eq_of_roundTrips _ _ (B.source i) (B.target i), comp_apply, ih]

/-- On torus values the backward arrow acts by the tangential coordinate
minus the label of the edge. -/
theorem vertexToTorus_backward (i : Fin D.length) (x : D.vertex i.castSucc) :
    D.vertexToTorus i.succ (B.backward i x) =
      (z - t i • 1) (D.vertexToTorus i.castSucc x) := by
  rw [vertexToTorus_succ, ← he, comp_apply, ← comp_apply (B.forward i), B.target]
  change D.vertexToTorus _ (B.coordinate i.castSucc x - t i • x) = _
  rw [map_sub, map_smul, D.vertexToTorus_coordinate B he hz]
  rfl

/-- Invariance under the tangential coordinate on the torus suffices
for every vertex intersection to be invariant. -/
theorem coordinate_mem_intersection {U : Submodule K W} (hu : ∀ y ∈ U, z y ∈ U)
    (j : Fin (D.length + 1)) (x : D.vertex j) (hx : x ∈ D.intersection U j) :
    B.coordinate j x ∈ D.intersection U j := by
  rw [mem_intersection_iff, D.vertexToTorus_coordinate B he hz]
  exact hu _ ((D.mem_intersection_iff U).mp hx)

variable (L : letI := D.torusModule; Submodule R W)
    (hL : letI := D.torusModule; ∀ y, D.parameter • y ∈ L → y ∈ L)

local notation "S" => (@Submodule.restrictScalars K R W _ _ _ _ D.torusModule _ D.torusTower L)
local notation "P" => D.intersection S

omit hz

/-- The subray carries a marked chain with the same labels. Its forward
maps are precisely the edges of the localized subray, and the coordinate
and backward maps intertwine the inclusions at all vertices. -/
theorem exists_boundaryChain_restrict
    (h₀ : ∀ x ∈ P 0, B.coordinate 0 x ∈ P 0) :
    ∃ C : BoundaryChain t (fun j ↦ ↥((D.restrict L hL).vertex j)),
      C.forward = (D.restrict L hL).edge ∧
      (∀ j (x : P j), (C.coordinate j x : D.vertex j) = B.coordinate j x.val) ∧
      ∀ i (x : P i.castSucc), (C.backward i x : D.vertex i.succ) = B.backward i x.val := by
  have hp (i : Fin D.length) : P i.succ = (P i.castSucc).comap (B.forward i) := by
    rw [he, intersection_succ]
  refine ⟨B.restrict hp h₀, ?_, B.coe_restrict_coordinate hp h₀, B.coe_restrict_backward hp h₀⟩
  funext i
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [B.coe_restrict_forward, he, coe_edge_restrict]

end Restrict

section Quotient

variable {K R W : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] (D : LocalizedRay K R W)
    {t : Fin D.length → K}
    (B : BoundaryChain t (fun j ↦ ↥(D.vertex j))) (he : B.forward = D.edge)
    (L : letI := D.torusModule; Submodule R W)
    (hL : letI := D.torusModule; ∀ y, D.parameter • y ∈ L → y ∈ L)

local notation "S" => (@Submodule.restrictScalars K R W _ _ _ _ D.torusModule _ D.torusTower L)
local notation "P" => D.intersection S

include he

/-- All marked relations descend to the quotient ray, preserving every
edge label. The vertex projections intertwine the coordinates and the
backward arrows. -/
theorem exists_boundaryChain_quotient
    (h₀ : ∀ x ∈ P 0, B.coordinate 0 x ∈ P 0) :
    ∃ C : BoundaryChain t (fun j ↦ ↥((D.quotient L hL).vertex j)),
      C.forward = (D.quotient L hL).edge ∧
      (∀ j x, C.coordinate j ((P j).mkQ x) = (P j).mkQ (B.coordinate j x)) ∧
      ∀ i x, C.backward i ((P i.castSucc).mkQ x) = (P i.succ).mkQ (B.backward i x) := by
  have hp (i : Fin D.length) : P i.succ = (P i.castSucc).comap (B.forward i) := by
    rw [he, intersection_succ]
  refine ⟨B.quotient hp h₀, ?_, B.quotient_coordinate_mk hp h₀, B.quotient_backward_mk hp h₀⟩
  funext i
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (P i.succ).mkQ_surjective x
  rw [mkQ_apply, B.quotient_forward_mk, he, edge_quotient_mk]

end Quotient

end QPainleve.ToricQConnection.LocalizedRay
