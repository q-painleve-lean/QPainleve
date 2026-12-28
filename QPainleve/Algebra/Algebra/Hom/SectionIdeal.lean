/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # The ideal of a section evaluated on algebra generators -/

public section

namespace AlgHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

/-- Pulling a section ideal back along an arbitrary point gives the ideal
of differences on any generating set. There are no finiteness conditions
on the algebra or the chosen generators. -/
theorem map_ker_eq_span_sub (φ : A →ₐ[R] R) (ψ : A →ₐ[R] B)
    {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    (RingHom.ker φ.toRingHom).map ψ.toRingHom =
      Ideal.span ((fun x ↦ ψ x - algebraMap R B (φ x)) '' s) := by
  let I := Ideal.span ((fun x ↦ ψ x - algebraMap R B (φ x)) '' s)
  apply le_antisymm
  · have h : (Ideal.Quotient.mkₐ R I).comp ψ =
        (Ideal.Quotient.mkₐ R I).comp ((Algebra.ofId R B).comp φ) := by
      apply ext_of_adjoin_eq_top hs
      intro x hx
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_image_of_mem _ hx))
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change ψ x ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mkₐ R I).comp ψ x = 0
    have hx' : φ x = 0 := RingHom.mem_ker.mp hx
    rw [h, AlgHom.comp_apply, AlgHom.comp_apply, hx', map_zero, map_zero]
  · rw [Ideal.span_le]
    rintro _ ⟨x, _, rfl⟩
    change ψ x - algebraMap R B (φ x) ∈ _
    rw [← ψ.commutes, ← map_sub]
    exact Ideal.mem_map_of_mem ψ.toRingHom (by simp [RingHom.mem_ker])

end AlgHom
