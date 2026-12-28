/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Interpolation with a simple pole and linear incidence conditions

Write a section with at most a simple pole at zero as a pair `(v, w)`
representing `v + w / x`. Its value at infinity is `v`. The condition at
a unit `z i` is equivalent to `z i • v + w ∈ H i`. The cleared equation also
makes sense for arbitrary scalars, without division or distinctness.
-/

public noncomputable section

open Module LinearMap

namespace QPainleve.SimplePole

section Semiring

variable {R M I : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (H : I → Submodule R M) (z : I → R)

/-- Pairs satisfying the cleared incidence conditions. -/
def sections : Submodule R (M × M) :=
  ⨅ i, (H i).comap (z i • LinearMap.fst R M M + LinearMap.snd R M M)

/-- The incidence submodule is the intersection of the individual inverse images. -/
theorem sections_def :
    sections H z = ⨅ i, (H i).comap (z i • LinearMap.fst R M M + LinearMap.snd R M M) := (rfl)

/-- Test the conditions one label at a time. -/
@[simp] theorem mem_sections_iff (p : M × M) :
    p ∈ sections H z ↔ ∀ i, z i • p.1 + p.2 ∈ H i := by
  simp [sections_def]

/-- At invertible nodes, these are exactly the conditions on actual values. -/
theorem mem_sections_iff_of_units (a : I → Rˣ) (p : M × M) :
    p ∈ sections H (fun i ↦ (a i : R)) ↔ ∀ i, p.1 + ((a i)⁻¹ : Rˣ) • p.2 ∈ H i := by
  rw [mem_sections_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← (H i).smul_mem_iff_of_isUnit (a i).isUnit (x := p.1 + _)]
  simp [smul_add, Units.smul_def, smul_smul]

/-- Evaluation at infinity. -/
def atInfinity : sections H z →ₗ[R] M :=
  (LinearMap.fst R M M).comp (sections H z).subtype

@[simp] theorem atInfinity_apply (p : sections H z) :
    atInfinity H z p = p.val.1 := by rfl

/-- Bijectivity means precisely that each constant term has one compatible polar term.
For unit nodes, negating this term recovers the interpolation problem in
`TauCeti.forall_existsUnique_sub_inv_smul_mem_iff_iInf_eq_bot_of_finrank_quotient_eq_one`. -/
theorem bijective_atInfinity_iff_forall_existsUnique :
    Function.Bijective (atInfinity H z) ↔ ∀ v, ∃! w, ∀ i, z i • v + w ∈ H i := by
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h v
    obtain ⟨p, hp, he⟩ := h v
    subst v
    refine ⟨p.val.2, (mem_sections_iff H z _).mp p.property, fun w hw ↦ ?_⟩
    exact congrArg (fun q ↦ q.val.2) (he ⟨(p.val.1, w), (mem_sections_iff H z _).mpr hw⟩ rfl)
  · intro h v
    obtain ⟨w, hw, he⟩ := h v
    refine ⟨⟨(v, w), (mem_sections_iff H z _).mpr hw⟩, rfl, fun p hp ↦ ?_⟩
    change p.val.1 = v at hp
    subst v
    exact Subtype.ext (Prod.ext rfl (he _ ((mem_sections_iff H z _).mp p.property)))

/-- The polar coefficient identifies the kernel with the common intersection. -/
def kerAtInfinityEquiv :
    LinearMap.ker (atInfinity H z) ≃ₗ[R] ↥(⨅ i, H i) where
  toFun p := ⟨p.val.val.2, by
    have h : p.val.val.1 = 0 := p.property
    simpa only [Submodule.mem_iInf, h, smul_zero, zero_add] using
      (mem_sections_iff H z p.val.val).mp p.val.property⟩
  invFun v := ⟨⟨(0, v.val), (mem_sections_iff H z _).mpr fun i ↦ by
    simpa using (iInf_le H i v.property)⟩, rfl⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext (show 0 = p.val.val.1 from
    (show p.val.val.1 = 0 from p.property).symm) rfl))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The polar coefficient is the coordinate on the kernel of evaluation. -/
@[simp] theorem kerAtInfinityEquiv_apply (p : LinearMap.ker (atInfinity H z)) :
    (kerAtInfinityEquiv H z p).val = p.val.val.2 := by rfl

/-- A common vector gives the pure pole with that numerator. -/
@[simp] theorem kerAtInfinityEquiv_symm_apply (w : ↥(⨅ i, H i)) :
    ((kerAtInfinityEquiv H z).symm w).val.val = (0, w.val) := by rfl

end Semiring

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (H : I → Submodule R M) (z : I → R)

/-- The value at infinity determines a section precisely when the intersection vanishes. -/
theorem injective_atInfinity_iff :
    Function.Injective (atInfinity H z) ↔ (⨅ i, H i) = ⊥ := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot]
  exact (kerAtInfinityEquiv H z).toEquiv.subsingleton_congr

/-- Joint surjectivity suffices to interpolate every prescribed value at infinity. -/
theorem surjective_atInfinity
    (h : Function.Surjective (LinearMap.pi fun i ↦ (H i).mkQ)) :
    Function.Surjective (atInfinity H z) := by
  intro v
  obtain ⟨w, hw⟩ := h (fun i ↦ -(z i • (H i).mkQ v))
  refine ⟨⟨(v, w), (mem_sections_iff H z _).mpr fun i ↦ ?_⟩, rfl⟩
  have he : (H i).mkQ w = -(z i • (H i).mkQ v) := congrFun hw i
  rw [← Submodule.ker_mkQ (H i), LinearMap.mem_ker, map_add, map_smul]
  exact add_eq_zero_iff_eq_neg.mpr (by rw [he, neg_neg])

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype I] (L : I → Submodule K V) (x : I → K)

/-- When the sum of codimensions is at most the ambient dimension, the common
intersection is the sole obstruction to interpolation at infinity. The hyperplane case is
`TauCeti.forall_existsUnique_sub_inv_smul_mem_iff_iInf_eq_bot_of_finrank_quotient_eq_one`. -/
theorem bijective_atInfinity_iff
    (hd : ∑ i, finrank K (V ⧸ L i) ≤ finrank K V) :
    Function.Bijective (atInfinity L x) ↔ (⨅ i, L i) = ⊥ := by
  refine ⟨fun h ↦ (injective_atInfinity_iff L x).mp h.1, fun h ↦
    ⟨(injective_atInfinity_iff L x).mpr h, surjective_atInfinity L x ?_⟩⟩
  have hi : Function.Injective (LinearMap.pi fun i ↦ (L i).mkQ) := by
    simpa only [← LinearMap.ker_eq_bot, LinearMap.ker_pi, Submodule.ker_mkQ] using h
  have hd' : finrank K V = finrank K (∀ i, V ⧸ L i) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    rwa [Module.finrank_pi_fintype]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd').mp hi

end Field

end QPainleve.SimplePole
