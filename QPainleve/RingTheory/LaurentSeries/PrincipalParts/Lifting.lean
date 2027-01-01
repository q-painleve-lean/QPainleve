/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Basic
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Submodule
import QPainleve.LinearAlgebra.Pi.Span
import QPainleve.RingTheory.LaurentSeries.Approximation

/-! # Lifting principal parts from a split span of expansions -/

public section

open scoped LaurentSeries PowerSeries LaurentPolynomial Pointwise
open LinearMap Function TauCeti.LaurentSeries

namespace Submodule

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⸨X⸩ (M i)] [∀ i, Module R⟦X⟧ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ i, Module R (M i)] [∀ i, IsScalarTower R R⸨X⸩ (M i)]
    {W : Type*} [AddCommGroup W] [Module R W]
    {P : ι → Submodule R W} {L : ∀ i, Submodule R⟦X⟧ (M i)}
    {f : W →ₗ[R] ∀ i, M i} (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hL : ∀ i w, f w i ∈ span R⸨X⸩ (L i : Set (M i)))

local notation "V" => (span R⸨X⸩ (Set.range f))
local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ (P i))

include hz hL in
/-- Each row may impose any condition implied by its lattice. The
expansion need not be injective and its span need not be the whole
product. No finiteness of the lattices or the coefficient ring is needed. -/
theorem surjective_pi_mkQ_of_span_eq_pi_map_proj
    (hp : ∀ i w, f w i ∈ L i → w ∈ P i)
    (hs : V = pi Set.univ (fun i ↦ Submodule.map (proj i) V)) :
    Surjective Δ := by
  let := Module.compHom (∀ i, M i) (algebraMap R[T;T⁻¹] R⸨X⸩)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ (∀ i, M i)
  have := IsScalarTower.to₁₂₄ R R[T;T⁻¹] R⸨X⸩ (∀ i, M i)
  obtain ⟨Q, hQ⟩ := (exists_restrictScalars_laurentPolynomial_iff (LinearMap.range f)).mpr hz
  have he : (Q : Set (∀ i, M i)) = Set.range f := by
    rw [← coe_restrictScalars R, hQ, LinearMap.coe_range]
  have hb : (Q : Set (∀ i, M i)) ⊆ span R⸨X⸩ (pi Set.univ L : Set (∀ i, M i)) := by
    rw [he, coe_pi, span_pi_of_zero_mem (fun i ↦ (L i).zero_mem)]
    rintro _ ⟨w, rfl⟩
    exact mem_pi.mpr fun i _ ↦ hL i w
  rw [surjective_pi_mkQ_iff_exists_sub_mem]
  intro x
  have hx : (fun i ↦ f (x i) i) ∈ span R⸨X⸩ (Q : Set (∀ i, M i)) := by
    rw [he, hs]
    exact mem_pi.mpr fun i _ ↦ ⟨f (x i), subset_span (Set.mem_range_self _), rfl⟩
  obtain ⟨y, hy, hv⟩ := exists_sub_mem_of_mem_laurentSeries_span hb hx
  obtain ⟨w, rfl⟩ := he.subset hy
  refine ⟨w, fun i ↦ hp i _ ?_⟩
  rw [map_sub]
  exact mem_pi.mp hv i (Set.mem_univ _)

end Submodule
