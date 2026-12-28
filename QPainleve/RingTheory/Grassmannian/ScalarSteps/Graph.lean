/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Block

/-! # Graphs specializing to different exchanged steps at a scalar collision -/

public noncomputable section

open LinearMap
open scoped Module.Grassmannian

namespace Module

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (a b : R) (C : W →ₗ[R] V)

local notation "T" => End.blockTriangular (a • (1 : End R V)) (b • (1 : End R W)) C

namespace Grassmannian

variable {r : ℕ} [Module.Finite R V] [Module.Projective R V]
    (hv : ∀ p, rankAtStalk (R := R) V p = r) (D : W →ₗ[R] V)

/-- The graph x = D y, in the order V × W, as a subbundle of corank r. -/
def graphRight : G(r, V × W; R) :=
  ofSurjective (LinearMap.id.coprod (-D))
    (by rw [← range_eq_top, range_coprod, range_id, top_sup_eq]) hv

@[simp] theorem mem_graphRight (x : V × W) :
    x ∈ (graphRight hv D).toSubmodule ↔ x.1 = D x.2 := by
  rw [graphRight, toSubmodule_ofSurjective, mem_ker]
  simp [← sub_eq_add_neg, sub_eq_zero]

theorem graphRight_injective :
    Function.Injective (graphRight (W := W) hv) := by
  intro D E he
  ext y
  have hx : (D y, y) ∈ (graphRight hv D).toSubmodule := by simp
  rw [he, mem_graphRight] at hx
  exact hx

/-- An exchanged graph exists exactly when the off-diagonal map is
divisible by the eigenvalue difference, with this specific quotient. -/
theorem graphRight_hasScalarSteps_iff :
    (graphRight hv D).HasScalarSteps T b a ↔ C = (b - a) • D := by
  rw [HasScalarSteps.iff_blockTriangular]
  constructor
  · intro h
    exact LinearMap.ext fun y ↦ by simpa using h.1 y
  · rintro rfl
    refine ⟨fun y ↦ by simp, fun x hx ↦ ?_⟩
    rw [mem_graphRight] at hx
    rw [hx, LinearMap.smul_apply]

/-- A regular parameter on the first factor makes this graph the only
possible extension, even among steps not assumed to be graphs. -/
theorem eq_graphRight_of_regular (hh : IsSMulRegular V (b - a)) (he : C = (b - a) • D)
    {Q : G(r, V × W; R)} (hq : Q.HasScalarSteps T b a) : Q = graphRight hv D := by
  apply eq_of_le
  intro x hx
  rw [mem_graphRight]
  have h := ((HasScalarSteps.iff_blockTriangular a b C).mp hq).2 x hx
  rw [he, LinearMap.smul_apply] at h
  exact hh h.symm

/-- At the scalar matrix all graphs are allowed. Thus the same special
input admits distinct outputs as soon as two graph maps differ. -/
theorem graphRight_collision (E : W →ₗ[R] V) (hne : D ≠ E) :
    let T₀ := End.blockTriangular (a • (1 : End R V)) (a • (1 : End R W)) 0
    (graphRight hv D).HasScalarSteps T₀ a a ∧
      (graphRight hv E).HasScalarSteps T₀ a a ∧ graphRight hv D ≠ graphRight hv E := by
  exact ⟨(graphRight_hasScalarSteps_iff a a 0 hv D).mpr (by simp),
    (graphRight_hasScalarSteps_iff a a 0 hv E).mpr (by simp),
    (graphRight_injective hv).ne hne⟩

end Grassmannian

end Module
