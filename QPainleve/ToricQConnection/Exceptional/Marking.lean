/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Exceptional.Sign
public import QPainleve.ToricQConnection.Ray.Index
public import TauCeti.Order.Filter.TendstoCofinite

/-!
# Multiplicities and exceptional classes of marked edges

The coefficient of a marked edge is the negative of its forward index.
Summing these coefficients along each ray gives its multiplicity. Negating
them gives the exceptional coordinates in the Picard group of the tower.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Filter.TendstoCofinite

namespace QPainleve.ToricQConnection

universe u

variable {ι : Type*} {n : ℕ}

/-- Summing the marked coefficients over each ray recovers its multiplicity. -/
theorem LocalizedRay.mapDomain_eq_multiplicity [Finite ι]
    {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R] [AddCommGroup W] [Module K W]
    (A : ι → LocalizedRay K R W) (s : Fin n → ι)
    (σ : (Σ r, Fin (A r).length) ≃ Fin n) (hs : ∀ r j, s (σ ⟨r, j⟩) = r)
    (d : Fin n → ℤ) (hd : ∀ r j, d (σ ⟨r, j⟩) = -((A r).edge j).index) :
    mapDomain s d = fun r ↦ (A r).multiplicity := by
  classical
  let := Fintype.ofFinite ι
  funext r
  rw [mapDomain_eq_sum_filter, Finset.sum_filter, ← Equiv.sum_comp σ, Fintype.sum_sigma]
  simp only [hs, hd, ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    LocalizedRay.multiplicity_def]

/-- With every blowup marked once, the negative coefficients at the marked
centres give the exceptional contribution of the edge maps. -/
theorem picardHom_eq_markedExceptionalContribution [Fintype ι]
    {K : Type*} [Ring K] {m : ι → ℕ} {V : ∀ r, Fin (m r + 1) → Type*}
    [∀ r j, AddCommGroup (V r j)] [∀ r j, Module K (V r j)]
    (edge : ∀ r (j : Fin (m r)), V r j.succ →ₗ[K] V r j.castSucc)
    {X Y : Scheme.{u}} (T : BlowupTower X n Y)
    (σ : (Σ r, Fin (m r)) ≃ Fin n) (d : Fin n → ℤ)
    (hd : ∀ r j, d (σ ⟨r, j⟩) = -(edge r j).index) :
    T.picardHom (0, -d) = markedExceptionalContribution (V := V) edge T σ.toEmbedding := by
  apply Additive.toMul.injective
  simp only [BlowupTower.picardHom_apply_toMul, toMul_zero, LineBundleClass.pullback_one,
    one_mul, markedExceptionalContribution_eq_sum, toMul_sum, toMul_zsmul,
    toMul_ofMul]
  rw [← Equiv.prod_comp σ, Fintype.prod_sigma]
  simp only [Pi.neg_apply, hd, neg_neg, Equiv.toEmbedding_apply]

end QPainleve.ToricQConnection
