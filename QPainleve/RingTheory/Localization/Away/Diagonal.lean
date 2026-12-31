/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Contracting
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-! # Finite cokernel at one end of a localization

The parameter need not act on the source as a scalar. It suffices to
lift it to a common surjective operator on sections.
-/

public section

open Function LinearMap

namespace Submodule

variable {A B R W ι : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    {a : A} [IsLocalization.Away a B] [Ring R] [AddCommGroup W] [Module R W]
    [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module A (M i)] [∀ i, Module B (M i)] [∀ i, IsScalarTower A B (M i)]
    {L : ∀ i, Submodule A (M i)} {P : ι → Submodule R W}

local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ (P i))

/-- Quotients defined by membership in lattices at a common parameter
cannot have a nonzero finite obstruction to simultaneous lifting. -/
theorem finite_cokernel_pi_mkQ_iff_surjective_of_localization
    (f : W → ∀ i, M i) {g : W →ₗ[R] W} (hg : Surjective g)
    (he : ∀ w i, f (g w) i = a • f w i)
    (hp : ∀ i w, w ∈ P i ↔ f w i ∈ L i)
    (hL : ∀ i w, f w i ∈ span B (L i : Set (M i))) :
    Module.Finite R ((∀ i, W ⧸ P i) ⧸ LinearMap.range Δ) ↔ Surjective Δ := by
  constructor
  · refine surjective_pi_mkQ_of_finite_cokernel_of_iterate P hg ?_ ?_
    · intro i w hw
      apply (hp i _).mpr
      rw [he]
      exact (L i).smul_mem _ ((hp i w).mp hw)
    · intro i w
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
        (fg_span_singleton (R := A) (f w i)).exists_smul_mem_of_le_span
          (Submonoid.powers a) (F := B) (M := L i)
          ((span_singleton_le_iff_mem _ ((span B (L i : Set (M i))).restrictScalars A)).mpr
            (hL i w))
      have ht : Semiconj (fun x ↦ f x i) g (a • ·) := fun x ↦ he x i
      refine ⟨n, (hp i _).mpr ?_⟩
      have hh := ht.iterate_right n w
      rw [smul_iterate] at hh
      rw [hh]
      exact hn _ (mem_span_singleton_self _)
  · intro h
    rw [range_eq_top.mpr h]
    infer_instance

end Submodule
