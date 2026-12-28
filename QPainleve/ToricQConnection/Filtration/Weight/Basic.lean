/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Defs
public import QPainleve.LinearAlgebra.Submodule.ScalarDefect

/-!
# Affine filtrations by weight modules

The full image of each bilinear action determines the target step. At a
boundary with an invertible evaluation, the scalar test recovers the action
of the normalized section without choosing a frame for the other weights.
-/

public section

open Submodule

namespace QPainleve.ToricQConnection

universe w

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

variable {ι Λ : Type*} [Fintype ι] {L : Λ → Type*}
    [∀ l, AddCommMonoid (L l)] [∀ l, Module R (L l)]
    (a : ∀ l, L l →ₗ[R] Module.End R M) (wgt : Λ → ι → ℤ)
    (β : ι → Λ) (p : ∀ i, L (β i) →ₗ[R] R)
    (d : ι → ℤ) (q : Rˣ) (P : ι → ℤ → Submodule R M)

/-- Intrinsic affine conditions. The modules L, action a and boundary
evaluations p are independent inputs. Their multiplication laws and
invertibility as modules belong to the algebra, outside this predicate. -/
structure HasWeightFiltration : Prop extends UniversalSteps.{w} d P where
  homogeneous : ∀ l i n, map₂ (a l) ⊤ (P i n) = P i (n + wgt l i)
  scalar : ∀ i (n : ℤ), ∀ x ∈ P i n, ∀ b : L (β i),
    a (β i) b x - (p i b * ↑(q ^ n)) • x ∈ P i (n + 1)

namespace HasWeightFiltration

variable {a wgt β p d q P}

/-- Each section acts with the prescribed degree at each label. -/
theorem le_comap_action (H : HasWeightFiltration.{w} a wgt β p d q P)
    {l : Λ} (b : L l) (i : ι) (n : ℤ) :
    P i n ≤ (P i (n + wgt l i)).comap (a l b) :=
  fun _ hx ↦ map₂_le.mp (H.homogeneous l i n).le b trivial _ hx

/-- This comparison is applied on a chart carrying generators z. The
global predicate has no such argument and requires no chosen origin. -/
theorem iff_chart (z : ∀ l, L l) (hz : ∀ l, span R {z l} = ⊤)
    (t : ι → Rˣ) (ht : ∀ i, p i (z (β i)) = (t i : R)) :
    HasWeightFiltration.{w} a wgt β p d q P ↔
      HasToricFiltration.{w} (fun l ↦ a l (z l)) wgt (fun i ↦ a (β i) (z (β i))) d q t P := by
  constructor
  · intro h
    refine ⟨h.toUniversalSteps, ?_, ?_⟩
    · intro l i n
      rw [← h.homogeneous, ← hz l, map₂_span_singleton_eq_map]
    · intro i n x hx
      rw [Units.val_mul, ← ht]
      exact h.scalar i n x hx _
  · intro h
    refine ⟨h.toUniversalSteps, ?_, ?_⟩
    · intro l i n
      rw [← hz l, map₂_span_singleton_eq_map, h.homogeneous]
    · intro i n x hx
      apply (Submodule.scalar_iff_generator _ _ (hz (β i)) _ _ _).mpr
      rw [ht, ← Units.val_mul]
      exact h.scalar i n x hx

end HasWeightFiltration

end QPainleve.ToricQConnection
