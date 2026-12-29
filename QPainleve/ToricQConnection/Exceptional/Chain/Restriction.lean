/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Exceptional.Chain

/-! # Restriction and quotient of a chain of marked factorizations

A sequence of full preimages along the forward arrows is preserved by
all backward arrows as soon as the base is invariant under the tangential
coordinate. This includes edges with repeated labels.
-/

public section

open LinearMap Module Submodule

namespace QPainleve.ToricQConnection.BoundaryChain

variable {K : Type*} [CommRing K] {n : ℕ} {t : Fin n → K}
    {V : Fin (n + 1) → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (B : BoundaryChain t V) {P : ∀ j, Submodule K (V j)}
    (hp : ∀ i : Fin n, P i.succ = (P i.castSucc).comap (B.forward i))
    (h₀ : ∀ x ∈ P 0, B.coordinate 0 x ∈ P 0)

include hp h₀ in
/-- Coordinate invariance propagates outward through inverse images. -/
theorem coordinate_mem_of_comap (j : Fin (n + 1)) :
    ∀ x ∈ P j, B.coordinate j x ∈ P j := by
  induction j using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    rw [hp]
    intro x hx
    rw [mem_comap, ← comp_apply, ← comp_eq_of_roundTrips _ _ (B.source i) (B.target i),
      comp_apply]
    exact ih _ hx

include hp h₀ in
/-- The round trip on the nearer vertex preserves its subspace, so the
backward arrow maps into the inverse image at the farther vertex. -/
theorem backward_mem_of_comap (i : Fin n) :
    ∀ x ∈ P i.castSucc, B.backward i x ∈ P i.succ := by
  intro x hx
  rw [hp, mem_comap, ← comp_apply, B.target]
  change B.coordinate i.castSucc x - t i • x ∈ P i.castSucc
  exact (P _).sub_mem (B.coordinate_mem_of_comap hp h₀ _ _ hx) ((P _).smul_mem _ hx)

/-- Restrict the full marked chain, including the backward arrows. -/
def restrict : BoundaryChain t (fun j ↦ ↥(P j)) where
  coordinate j := (B.coordinate j).restrict (B.coordinate_mem_of_comap hp h₀ j)
  forward i := (B.forward i).restrict (fun _ hx ↦ (hp i).le hx)
  backward i := (B.backward i).restrict (B.backward_mem_of_comap hp h₀ i)
  source i := LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (B.source i) x.val)
  target i := LinearMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (B.target i) x.val)

/-- The marked chain induced on all vertex quotients. -/
def quotient : BoundaryChain t (fun j ↦ V j ⧸ P j) where
  coordinate j := (P j).mapQ (P j) (B.coordinate j) fun _ hx ↦
    B.coordinate_mem_of_comap hp h₀ j _ hx
  forward i := (P i.succ).mapQ (P i.castSucc) (B.forward i) (hp i).le
  backward i := (P i.castSucc).mapQ (P i.succ) (B.backward i) fun _ hx ↦
    B.backward_mem_of_comap hp h₀ i _ hx
  source i := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (P i.succ).mkQ_surjective x
    have h := congrArg (P i.succ).mkQ (DFunLike.congr_fun (B.source i) y)
    change _ = (P _).mkQ (B.coordinate _ y - t i • y) at h
    rw [map_sub, map_smul] at h
    exact h
  target i := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (P i.castSucc).mkQ_surjective x
    have h := congrArg (P i.castSucc).mkQ (DFunLike.congr_fun (B.target i) y)
    change _ = (P _).mkQ (B.coordinate _ y - t i • y) at h
    rw [map_sub, map_smul] at h
    exact h

variable (j : Fin (n + 1)) (i : Fin n)

@[simp] theorem coe_restrict_coordinate (x : P j) :
    ((B.restrict hp h₀).coordinate j x : V j) = B.coordinate j x := by rfl

@[simp] theorem coe_restrict_forward (x : P i.succ) :
    ((B.restrict hp h₀).forward i x : V i.castSucc) = B.forward i x := by rfl

@[simp] theorem coe_restrict_backward (x : P i.castSucc) :
    ((B.restrict hp h₀).backward i x : V i.succ) = B.backward i x := by rfl

@[simp] theorem quotient_coordinate_mk (x : V j) :
    (B.quotient hp h₀).coordinate j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (B.coordinate j x) := by rfl

@[simp] theorem quotient_forward_mk (x : V i.succ) :
    (B.quotient hp h₀).forward i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (B.forward i x) := by rfl

@[simp] theorem quotient_backward_mk (x : V i.castSucc) :
    (B.quotient hp h₀).backward i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (B.backward i x) := by rfl

end QPainleve.ToricQConnection.BoundaryChain
