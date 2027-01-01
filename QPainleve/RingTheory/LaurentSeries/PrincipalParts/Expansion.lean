/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.PolynomialSubmodule
import QPainleve.RingTheory.LaurentSeries.Approximation

/-! # Principal parts of a spanning Laurent expansion -/

public section

open scoped LaurentSeries PowerSeries LaurentPolynomial Pointwise
open Submodule TauCeti.LaurentSeries

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M]
    {L : Submodule R⟦X⟧ M}

namespace LinearMap

variable [IsScalarTower R R⸨X⸩ M] {W : Type*} [AddCommGroup W] [Module R W]
    {f : W →ₗ[R] M} (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)

include hz

section

local notation "act" => Module.compHom M (algebraMap R[T;T⁻¹] R⸨X⸩)

omit [Module R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] in
private theorem exists_laurentPolynomial_range :
    letI := act
    ∃ Q : Submodule R[T;T⁻¹] M, (Q : Set M) = Set.range f := by
  let := act
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ M
  have := IsScalarTower.to₁₂₄ R R[T;T⁻¹] R⸨X⸩ M
  obtain ⟨Q, hQ⟩ := (exists_restrictScalars_laurentPolynomial_iff (LinearMap.range f)).mpr hz
  exact ⟨Q, by rw [← Submodule.coe_restrictScalars R, hQ, LinearMap.coe_range]⟩

omit [IsScalarTower R R⟦X⟧ M] in
/-- Every series combination of expansions can be approximated modulo
the lattice by a single expansion, even for a proper series span. -/
theorem exists_sub_mem_of_mem_laurentSeries_span_range
    (hL : ∀ w, f w ∈ span R⸨X⸩ (L : Set M))
    {x : M} (hx : x ∈ span R⸨X⸩ (Set.range f)) : ∃ w, x - f w ∈ L := by
  let := act
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ M
  obtain ⟨Q, he⟩ := exists_laurentPolynomial_range hz
  have hb : (Q : Set M) ⊆ span R⸨X⸩ (L : Set M) := he.subset.trans (Set.range_subset_iff.mpr hL)
  rw [← he] at hx
  obtain ⟨y, hy, hv⟩ := exists_sub_mem_of_mem_laurentSeries_span hb hx
  obtain ⟨w, rfl⟩ := he.subset hy
  exact ⟨w, hv⟩

omit [IsScalarTower R R⟦X⟧ M] in
/-- Expansions lying in a power series submodule generate exactly the
part of it in the Laurent span. The expansion map may have a kernel. -/
theorem span_image_preimage_eq_restrictScalars_inf
    (hL : ∀ w, f w ∈ span R⸨X⸩ (L : Set M)) :
    span R⟦X⟧ (f '' (f ⁻¹' (L : Set M))) =
      (span R⸨X⸩ (Set.range f)).restrictScalars R⟦X⟧ ⊓ L := by
  let := act
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ M
  obtain ⟨Q, he⟩ := exists_laurentPolynomial_range hz
  rw [Set.image_preimage_eq_inter_range, Set.inter_comm, ← he]
  exact span_inter_eq_restrictScalars_inf (he.subset.trans (Set.range_subset_iff.mpr hL))

end

omit [IsScalarTower R R⸨X⸩ M] in
/-- A spanning expansion recovers a full lattice from the algebraic
preimage by taking its power series span. -/
theorem span_image_preimage_eq_of_span_eq_top
    (hf : span R⸨X⸩ (Set.range f) = ⊤) (hL : span R⸨X⸩ (L : Set M) = ⊤) :
    span R⟦X⟧ (f '' (f ⁻¹' (L : Set M))) = L := by
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ M
  rw [span_image_preimage_eq_restrictScalars_inf hz (by simp [hL]), hf,
    restrictScalars_top, top_inf_eq]

omit [IsScalarTower R R⸨X⸩ M] in
/-- A spanning expansion realizes every principal part. -/
theorem range_sup_restrictScalars_eq_top_of_span_eq_top
    (hf : span R⸨X⸩ (Set.range f) = ⊤) (hL : span R⸨X⸩ (L : Set M) = ⊤) :
    LinearMap.range f ⊔ L.restrictScalars R = ⊤ := by
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ M
  apply top_unique
  intro x hx
  obtain ⟨w, hw⟩ := exists_sub_mem_of_mem_laurentSeries_span_range hz
    (L := L) (by simp [hL]) (x := x) (by rw [hf]; exact hx)
  exact mem_sup.mpr ⟨f w, ⟨w, rfl⟩, x - f w, hw, add_sub_cancel ..⟩

end LinearMap
