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

-- Choosing the first edge embeds each nonempty ray into its label's finite fiber.
private theorem mapDomain_eq_on_nonempty_rays :
    ∃ _ : TendstoCofinite (fun r : {r // 0 < (A r).length} ↦ ρ r),
      mapDomain s v = mapDomain (fun r : {r // 0 < (A r).length} ↦ ρ r)
        (fun r ↦ (A r).multiplicity) := by
  let I := {r // 0 < (A r).length}
  let first : I ↪ (Σ r, Fin (A r).length) :=
    ⟨fun r ↦ ⟨r, ⟨0, r.property⟩⟩, fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst h)⟩
  have ht : TendstoCofinite (fun r : I ↦ ρ r) := by
    rw [show (fun r : I ↦ ρ r) = s ∘ (first.trans σ) from
      funext fun r ↦ (hs r ⟨0, r.property⟩).symm]
    infer_instance
  let e : (Σ r : I, Fin (A r).length) ↪ (Σ r, Fin (A r).length) :=
    (Function.Embedding.subtype _).sigmaMap (fun _ ↦ Function.Embedding.refl _)
  refine ⟨ht, mapDomain_eq_mapDomain_multiplicity (fun r : I ↦ A r) (e.trans σ)
    s (fun r ↦ ρ r) (fun r ↦ hs r) v ?_ (fun r ↦ hv r)⟩
  intro a ha
  apply hzero
  rintro ⟨⟨r, j⟩, rfl⟩
  exact ha ⟨⟨⟨r, Nat.zero_lt_of_lt j.isLt⟩, j⟩, rfl⟩

variable (hf : ∀ r, (A r).FiniteEdges)

include hf

/-- Individual signed edge degrees may cancel, but the totals are nonnegative. -/
theorem mapDomain_nonneg_of_edge_index [∀ r, Module.Finite K (ker (A r).toTorus)] :
    0 ≤ mapDomain s v := by
  obtain ⟨ht, he⟩ := mapDomain_eq_on_nonempty_rays A σ s ρ hs v hzero hv
  rw [he]
  intro b
  rw [mapDomain_apply]
  exact Finset.sum_nonneg fun r _ ↦
    ((A r).multiplicity_nonneg_and_eq_zero_iff_of_finite_ker (hf r)).1

/-- All grouped degrees vanish precisely for a finite-dimensional torus. -/
theorem mapDomain_eq_zero_iff_finite_of_edge_index
    [Module.Finite K (ker (gluingDifference (fun r ↦ (A r).toTorus)))] :
    mapDomain s v = 0 ↔ Module.Finite K W := by
  obtain ⟨ht, he⟩ := mapDomain_eq_on_nonempty_rays A σ s ρ hs v hzero hv
  rw [he,
    ← forall_multiplicity_eq_zero_iff_finite A hf]
  rw [mapDomain_eq_zero_iff_of_nonneg (fun r : {r // 0 < (A r).length} ↦ ρ r) (fun r ↦
    (multiplicity_nonneg_and_eq_zero_iff A r (hf r)).1)]
  constructor
  · intro h r
    by_cases hr : 0 < (A r).length
    · exact congrFun h ⟨r, hr⟩
    · have : IsEmpty (Fin (A r).length) := ⟨fun j ↦ hr (Nat.zero_lt_of_lt j.isLt)⟩
      rw [multiplicity_def, Finset.sum_of_isEmpty]
  · exact fun h ↦ funext fun r ↦ h r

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
