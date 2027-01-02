/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Flat.ProjectiveDimension
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange

/-! # Faithfully flat descent of finite projective modules of prescribed rank -/

public section

open scoped TensorProduct

/-- Finite projectivity descends along a faithfully flat extension
without any constancy assumption on the rank. -/
theorem Module.finite_projective_of_baseChange {R S M : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [AddCommGroup M] [Module R M] [Module.Finite S (S ⊗[R] M)]
    [Module.Projective S (S ⊗[R] M)] : Module.Finite R M ∧ Module.Projective R M := by
  have := Module.finitePresentation_of_projective S (S ⊗[R] M)
  have : Module.FinitePresentation R M :=
    .of_finitePresentation_tensorProduct_of_faithfullyFlat S
  exact ⟨inferInstance, Module.Projective.of_projective_tensorProduct R M S⟩

/-- If a faithfully flat base change of a module is finite projective of constant
rank `r`, the original module is finite projective of the same rank. -/
theorem Module.finite_projective_rank_of_baseChange {R S M : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [AddCommGroup M] [Module R M] [Module.Finite S (S ⊗[R] M)]
    [Module.Projective S (S ⊗[R] M)] {r : ℕ}
    (h : ∀ p : PrimeSpectrum S, Module.rankAtStalk (S ⊗[R] M) p = r) :
    Module.Finite R M ∧ Module.Projective R M ∧ ∀ p : PrimeSpectrum R,
      Module.rankAtStalk M p = r := by
  obtain ⟨hf, hp⟩ := Module.finite_projective_of_baseChange (R := R) (S := S) (M := M)
  refine ⟨hf, hp, ?_⟩
  exact funext_iff.mp ((TauCeti.Module.rankAtStalk_tensorProduct_eq_iff_of_comap_surjective
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S)) (n := r)).mp (funext h))
