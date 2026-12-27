/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.End.Filtration
public import QPainleve.RingTheory.Polynomial.ModuleBasis

/-!
# An affine chart basis from the first two pole bounds

In the chart with parameter `X`, take the increasing filtration obtained by
allowing more poles at the opposite end. The first step has a basis consisting
of a distinguished family, its shifts and auxiliary vectors. The chart basis
keeps the distinguished family and the auxiliary vectors.
-/

public noncomputable section

open Polynomial Submodule Module

namespace QPainleve.ToricQConnection

section

variable {R M ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {T : Module.End R M} {U : ℕ → Submodule R M} {v : ι → M} {w : κ → M}

local notation "P" => span R (Set.range v)

/-- A first-step basis breaks into a complement and the image of the initial
step. Strictness of the first shift gives independence modulo the whole image. -/
theorem firstStep_decomposition
    (h₀ : U 0 = span R (Set.range w))
    (h₁ : U 1 = span R (Set.range (Sum.elim v (T ∘ w))))
    (hb : LinearIndependent R (Sum.elim v (T ∘ w)))
    (ht : (U 1).comap T ≤ U 0) :
    LinearIndependent R v ∧ U 1 = P ⊔ (U 0).map T ∧ Disjoint P (LinearMap.range T) := by
  have hd := hb.disjoint_span_image Set.isCompl_range_inl_range_inr.disjoint
  rw [← Set.range_comp, ← Set.range_comp] at hd
  have he : U 1 = P ⊔ (U 0).map T := by
    rw [h₁, Set.Sum.elim_range, span_union, h₀, Submodule.map_span, Set.range_comp]
  refine ⟨hb.comp Sum.inl Sum.inl_injective, he, Module.End.disjoint_range_of_disjoint_map
    (le_sup_left.trans he.ge) ht ?_⟩
  rw [h₀, Submodule.map_span, ← Set.range_comp]
  exact hd

end

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module R[X] M] [IsScalarTower R R[X] M] {U : ℕ → Submodule R M}
  {v : ι → M} {w : κ → M}

local notation "T" => DistribSMul.toLinearMap R M (X : R[X])
local notation "P" => span R (Set.range v)

/-- A first-step basis of the form `(v, X w)`, with `w` spanning the initial
step inside the span of `v`, yields a polynomial basis `v` of the chart.
The preimage bound puts the kernel of multiplication by `X` in the initial step,
where independence of the shifted family forces it to vanish. -/
def chartBasis (hex : ⨆ n, U n = ⊤)
    (h₀ : U 0 = span R (Set.range w)) (hv : U 0 ≤ P)
    (h₁ : U 1 = span R (Set.range (Sum.elim v (T ∘ w))))
    (hb : LinearIndependent R (Sum.elim v (T ∘ w)))
    (ht : (U 1).comap T ≤ U 0)
    (hs : ∀ n, U (n + 2) = U (n + 1) ⊔ (U (n + 1)).map T) :
    Basis ι R[X] M := by
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    have hk : LinearMap.ker T ≤ U 0 := (LinearMap.ker_le_comap T).trans ht
    apply (disjoint_of_le_iff_left_eq_bot hk).mp
    rw [h₀]
    exact (Submodule.range_ker_disjoint (linearIndependent_sum.mp hb).2.1).symm
  let h := firstStep_decomposition h₀ h₁ hb ht
  let hu := Module.End.eq_sup_map_of_succ (hv.trans (le_sup_left.trans h.2.1.ge)) h.2.1 hs
  exact (Basis.span h.1).ofPolynomialFiltration hi h.2.2 hex hv (fun n ↦ (hu n).le)

@[simp] theorem chartBasis_apply (hex : ⨆ n, U n = ⊤)
    (h₀ : U 0 = span R (Set.range w)) (hv : U 0 ≤ P)
    (h₁ : U 1 = span R (Set.range (Sum.elim v (T ∘ w))))
    (hb : LinearIndependent R (Sum.elim v (T ∘ w)))
    (ht : (U 1).comap T ≤ U 0)
    (hs : ∀ n, U (n + 2) = U (n + 1) ⊔ (U (n + 1)).map T) (i : ι) :
    chartBasis hex h₀ hv h₁ hb ht hs i = v i := by
  simp [chartBasis]

end QPainleve.ToricQConnection
