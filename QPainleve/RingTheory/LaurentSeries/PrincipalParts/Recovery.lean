/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Span.Basic
import QPainleve.LinearAlgebra.Span.Preimage

/-!
# Recovering formal lattices from simultaneous bounds

One expansion into the product suffices. Even after imposing all the
bounds at once, projecting the permissible expansions to a single
factor generates its prescribed power series lattice.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open Submodule TauCeti.LaurentSeries

namespace LinearMap

variable {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {f : W →ₗ[R] ∀ i, M i}
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    {L : ∀ i, Submodule R⟦X⟧ (M i)} (hL : ∀ i, span R⸨X⸩ (L i : Set (M i)) = ⊤)

local notation "U" => Submodule.pi Set.univ L

include hz hf hL

/-- The joint bounds recover the whole product lattice. -/
theorem span_image_forall_mem_eq_pi :
    span R⟦X⟧ (f '' {w | ∀ i, f w i ∈ L i}) = U := by
  have he : {w | ∀ i, f w i ∈ L i} = f ⁻¹' (U : Set (∀ i, M i)) := by
    ext w
    simp
  rw [he]
  exact span_image_preimage_eq_of_span_eq_top hz hf (Submodule.span_pi_eq_top hL)

/-- Recover a single factor even when the sections are constrained in
all other factors. -/
theorem span_image_proj_forall_mem (i : ι) :
    span R⟦X⟧ ((fun w ↦ f w i) '' {w | ∀ i, f w i ∈ L i}) = L i := by
  let e : (∀ i, M i) →ₗ[R⟦X⟧] M i := proj i
  have he : e '' (U : Set (∀ i, M i)) = (L i : Set (M i)) := by
    rw [coe_pi]
    exact Set.eval_image_univ_pi (i := i) ⟨0, fun j _ ↦ (L j).zero_mem⟩
  have h := span_image_of_commutes (a := _root_.id) (b := e) (g := fun w ↦ f w i)
    (span_image_forall_mem_eq_pi hz hf hL) (fun _ ↦ rfl)
  rwa [Set.image_id, he, span_eq] at h

/-- The order on all factors is detected by the simultaneous algebraic
bounds. Only the smaller family needs to span. -/
theorem forall_mem_subset_iff {K : ∀ i, Submodule R⟦X⟧ (M i)} :
    {w | ∀ i, f w i ∈ L i} ⊆ {w | ∀ i, f w i ∈ K i} ↔ L ≤ K := by
  refine ⟨fun h i ↦ ?_, fun h _ hw i ↦ h i (hw i)⟩
  rw [← span_image_proj_forall_mem hz hf hL i, span_image_le_iff]
  exact fun _ hw ↦ h hw i

end LinearMap
