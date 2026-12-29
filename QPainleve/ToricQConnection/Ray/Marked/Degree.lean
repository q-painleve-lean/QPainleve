/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Index
public import QPainleve.Order.Filter.MapDomain

/-! # Ray multiplicities from the degrees of marked edges -/

public section

open Filter Filter.TendstoCofinite LinearMap

namespace QPainleve.ToricQConnection.LocalizedRay

variable {K R W ι : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] (A : ι → LocalizedRay K R W)
    {α : Type*} (σ : (Σ r, Fin (A r).length) ↪ α)
    {β : Type*} (s : α → β) [TendstoCofinite s] (ρ : ι → β) (hs : ∀ r j, s (σ ⟨r, j⟩) = ρ r)
    (v : α → ℤ) (hzero : ∀ a ∉ Set.range σ, v a = 0)
    (hv : ∀ r j, v (σ ⟨r, j⟩) = -((A r).edge j).index)

section

include hs hzero hv

/-- Summing the marked degrees over a label gives the total multiplicity
of the rays carrying that label, including zero on unused labels. -/
theorem mapDomain_eq_mapDomain_multiplicity [TendstoCofinite ρ] :
    mapDomain s v = mapDomain ρ (fun r ↦ (A r).multiplicity) := by
  rw [mapDomain_eq_mapDomain_sum_of_sigmaEmbedding s ρ σ hs v hzero]
  simp only [hv, multiplicity_def]

/-- A weight on labels computes the same degree before or after grouping. -/
theorem dotProduct_mapDomain_eq_sum_mul_multiplicity [Fintype ι] [Fintype β] (h : β → ℤ) :
    h ⬝ᵥ mapDomain s v = ∑ r, h (ρ r) * (A r).multiplicity := by
  rw [mapDomain_eq_mapDomain_multiplicity A σ s ρ hs v hzero hv,
    sum_mul_mapDomain ρ h (fun r ↦ (A r).multiplicity)]
  rfl

variable [TendstoCofinite ρ]
    (hf : ∀ r, (A r).FiniteEdges)

include hf

/-- Individual signed edge degrees may cancel, but the totals are nonnegative. -/
theorem mapDomain_nonneg_of_edge_index [∀ r, Module.Finite K (ker (A r).toTorus)] :
    0 ≤ mapDomain s v := by
  rw [mapDomain_eq_mapDomain_multiplicity A σ s ρ hs v hzero hv]
  intro b
  rw [mapDomain_apply]
  exact Finset.sum_nonneg fun r _ ↦
    ((A r).multiplicity_nonneg_and_eq_zero_iff_of_finite_ker (hf r)).1

/-- All grouped degrees vanish precisely for a finite-dimensional torus. -/
theorem mapDomain_eq_zero_iff_finite_of_edge_index
    [Module.Finite K (ker (gluingDifference (fun r ↦ (A r).toTorus)))] :
    mapDomain s v = 0 ↔ Module.Finite K W := by
  rw [mapDomain_eq_mapDomain_multiplicity A σ s ρ hs v hzero hv,
    ← forall_multiplicity_eq_zero_iff_finite A hf]
  rw [mapDomain_eq_zero_iff_of_nonneg ρ (fun r ↦
    (multiplicity_nonneg_and_eq_zero_iff A r (hf r)).1)]
  exact funext_iff

end

/-- Each marked fiber computes the multiplicity of its ray, even when
the set of rays itself is infinite. -/
theorem mapDomain_eq_multiplicity {J : Type*} (s : J → ι) [TendstoCofinite s]
    (σ : (Σ r, Fin (A r).length) ↪ J) (hs : ∀ r j, s (σ ⟨r, j⟩) = r)
    (d : J → ℤ) (hzero : ∀ i ∉ Set.range σ, d i = 0)
    (hd : ∀ r j, d (σ ⟨r, j⟩) = -((A r).edge j).index) :
    mapDomain s d = fun r ↦ (A r).multiplicity := by
  rw [mapDomain_eq_mapDomain_multiplicity A σ s _root_.id hs d hzero hd, mapDomain_id]

end QPainleve.ToricQConnection.LocalizedRay
