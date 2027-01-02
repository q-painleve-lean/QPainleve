/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Polynomial.Submodule
import QPainleve.RingTheory.LaurentSeries.Approximation

/-! # Principal parts of a spanning Laurent expansion -/

public section

open scoped LaurentSeries PowerSeries LaurentPolynomial Pointwise
open Submodule TauCeti.LaurentSeries

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M]
    {L : Submodule R⟦X⟧ M}

namespace LinearMap

variable [IsScalarTower R R⸨X⸩ M] {W : Type*} [AddCommMonoid W] [Module R W]
    {f : W →ₗ[R] M} (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)

include hz

section

local notation "act" => Module.compHom M (algebraMap R[T;T⁻¹] R⸨X⸩)

omit [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] in
private theorem exists_laurentPolynomial_range
    (hL : ∀ w, f w ∈ span R⸨X⸩ (L : Set M)) :
    letI := act
    ∃ Q : Submodule R[T;T⁻¹] M, (Q : Set M) = Set.range f ∧
      (Q : Set M) ⊆ span R⸨X⸩ (L : Set M) := by
  let := act
  obtain ⟨Q, he⟩ := (LinearMap.range f).exists_laurentPolynomial_of_unitX_smul_eq hz
  rw [LinearMap.coe_range] at he
  exact ⟨Q, he, he.subset.trans (Set.range_subset_iff.mpr hL)⟩

omit [IsScalarTower R R⟦X⟧ M] in
/-- Every series combination of expansions can be approximated modulo
the lattice by a single expansion, even for a proper series span. -/
theorem exists_sub_mem_of_mem_laurentSeries_span_range
    (hL : ∀ w, f w ∈ span R⸨X⸩ (L : Set M))
    {x : M} (hx : x ∈ span R⸨X⸩ (Set.range f)) : ∃ w, x - f w ∈ L := by
  let := act
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ M
  obtain ⟨Q, he, hb⟩ := exists_laurentPolynomial_range hz hL
  rw [← he] at hx
  obtain ⟨y, hy, hv⟩ := exists_sub_mem_of_mem_laurentSeries_span hb hx
  obtain ⟨w, rfl⟩ := he.subset hy
  exact ⟨w, hv⟩

variable (f) in
omit [IsScalarTower R R⟦X⟧ M] in
/-- Expansions lying in a power series submodule generate exactly the
part of it in the Laurent span. The expansion map may have a kernel. -/
theorem span_image_preimage_eq_restrictScalars_inf
    (hL : ∀ w, f w ∈ span R⸨X⸩ (L : Set M)) :
    span R⟦X⟧ (f '' (f ⁻¹' (L : Set M))) =
      (span R⸨X⸩ (Set.range f)).restrictScalars R⟦X⟧ ⊓ L := by
  let := act
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ M
  obtain ⟨Q, he, hb⟩ := exists_laurentPolynomial_range hz hL
  rw [Set.image_preimage_eq_inter_range, Set.inter_comm, ← he]
  exact Q.span_inter_eq_restrictScalars_inf hb

end

variable (f) in
omit [IsScalarTower R R⸨X⸩ M] in
/-- An expansion recovers a lattice from its preimage when their
Laurent spans agree, even inside a proper Laurent submodule. -/
theorem span_image_preimage_eq_of_span_eq
    (he : span R⸨X⸩ (L : Set M) = span R⸨X⸩ (Set.range f)) :
    span R⟦X⟧ (f '' (f ⁻¹' (L : Set M))) = L := by
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ M
  rw [f.span_image_preimage_eq_restrictScalars_inf hz (fun w ↦ by
    rw [he]; exact subset_span (Set.mem_range_self w)), ← he]
  exact inf_eq_right.mpr fun _ hx ↦ subset_span hx

variable (f) in
omit [IsScalarTower R R⸨X⸩ M] in
/-- A power series submodule inside the Laurent span of an expansion is uniquely
determined by its preimage, whenever the reference submodule has the same Laurent span. -/
theorem eq_iff_forall_mem_iff_of_span_eq {K : Submodule R⟦X⟧ M}
    (he : span R⸨X⸩ (L : Set M) = span R⸨X⸩ (Set.range f))
    (hK : span R⸨X⸩ (K : Set M) ≤ span R⸨X⸩ (Set.range f)) :
    K = L ↔ ∀ w, f w ∈ K ↔ f w ∈ L := by
  refine ⟨fun h w ↦ h ▸ Iff.rfl, fun h ↦ ?_⟩
  have hpre : f ⁻¹' (K : Set M) = f ⁻¹' (L : Set M) := Set.ext h
  have hL := f.span_image_preimage_eq_of_span_eq hz he
  have hle : L ≤ K := by
    rw [← hL, ← hpre]
    exact span_le.mpr (Set.image_preimage_subset ..)
  have hKeq : span R⸨X⸩ (K : Set M) = span R⸨X⸩ (Set.range f) :=
    le_antisymm hK (he.ge.trans (span_mono hle))
  rw [← f.span_image_preimage_eq_of_span_eq hz hKeq, hpre, hL]

omit [IsScalarTower R R⸨X⸩ M] in
/-- An endomorphism preserving the expansion range carries the Laurent span
into the sum of the image of the lattice and the expansion range. -/
theorem map_span_range_restrictScalars_le_sup_range
    (hL : ∀ w, f w ∈ span R⸨X⸩ (L : Set M))
    {e : M →ₗ[R] M} (he : f.range.map e ≤ f.range) :
    letI := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ M
    ((span R⸨X⸩ (Set.range f)).restrictScalars R).map e ≤
      (L.restrictScalars R).map e ⊔ f.range := by
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ M
  refine le_trans (b := (L.restrictScalars R ⊔ f.range).map e) ?_ ?_
  · apply Submodule.map_mono
    intro x hx
    obtain ⟨w, hw⟩ := exists_sub_mem_of_mem_laurentSeries_span_range hz hL hx
    exact mem_sup.mpr ⟨x - f w, hw, f w, ⟨w, rfl⟩, sub_add_cancel ..⟩
  · rw [Submodule.map_sup]
    exact sup_le_sup_left he _

omit [IsScalarTower R R⸨X⸩ M] in
/-- Translating the lattice by a linear equivalence preserving the expansion image
still allows every principal part to be realized. -/
theorem smul_restrictScalars_sup_range_eq_top_of_span_eq_top
    (hf : span R⸨X⸩ (Set.range f) = ⊤) (hL : span R⸨X⸩ (L : Set M) = ⊤)
    {e : M ≃ₗ[R] M} (he : e • f.range ≤ f.range) :
    e • L.restrictScalars R ⊔ f.range = ⊤ := by
  have h := map_span_range_restrictScalars_le_sup_range hz (L := L)
    (e := e.toLinearMap) (by simp [hL]) he
  rw [hf, restrictScalars_top, show (⊤ : Submodule R M).map e.toLinearMap = ⊤ from
    (Submodule.map_eq_top_iff (e := e)).mpr rfl] at h
  exact top_unique h

omit [IsScalarTower R R⸨X⸩ M] in
/-- A spanning expansion realizes every principal part. -/
theorem range_sup_restrictScalars_eq_top_of_span_eq_top
    (hf : span R⸨X⸩ (Set.range f) = ⊤) (hL : span R⸨X⸩ (L : Set M) = ⊤) :
    LinearMap.range f ⊔ L.restrictScalars R = ⊤ := by
  simpa only [one_smul, sup_comm] using
    smul_restrictScalars_sup_range_eq_top_of_span_eq_top hz hf hL
      (e := 1) (one_smul _ _).le

end LinearMap
