/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.PrincipalParts.Projective
public import QPainleve.Algebra.Module.Filtration.Intersection
public import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import TauCeti.RingTheory.Flat.Pi
import TauCeti.LinearAlgebra.Exact

/-!
# Splitting the diagonal of principal parts

At a surjective bound a projective intersection gives projectivity
of the ambient module. In particular these hypotheses imply flatness.
No assertion about the kernels at arbitrary tighter bounds is needed.
-/

public section

open Module LinearMap

namespace Submodule

section Ring

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ j, F i j = ⊤)
    (hp : ∀ i, ∀ j < b i, Projective R ((F i j).Subquotient (F i (j + 1))))

local notation "I" => intersectionStep F b
local notation "D" => (LinearMap.pi fun i ↦ mkQ (F i (b i)))

/-- The diagonal and the inclusion of the simultaneous step are exact. -/
theorem exact_subtype_pi_mkQ :
    Function.Exact (I).subtype D := by
  rw [LinearMap.exact_iff, ker_pi, range_subtype, intersectionStep_def]
  simp only [ker_mkQ]

include ha hex hp in
/-- The module of principal parts at a tuple of levels is projective
for a finite collection of exhaustive filtrations. -/
theorem projective_pi_quotient_of_projective_grades [Finite ι] :
    Projective R (∀ i, M ⧸ F i (b i)) := by
  have h (i : ι) := projective_quotient_of_projective_grades (ha i) (hex i) (hp i)
  infer_instance

variable [Projective R (∀ i, M ⧸ F i (b i))]
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (F i (b i)).mkQ))

include hs

/-- A surjective diagonal splits, with first summand the specified
intersection and projection to the second summand the diagonal itself. -/
theorem exists_equiv_prod_of_surjective_diagonal :
    ∃ e : M ≃ₗ[R] ↥I × (∀ i, M ⧸ F i (b i)),
      (I).subtype = e.symm.toLinearMap ∘ₗ LinearMap.inl R (↥I) (∀ i, M ⧸ F i (b i)) ∧
      D = LinearMap.snd R (↥I) (∀ i, M ⧸ F i (b i)) ∘ₗ e.toLinearMap :=
  (exact_subtype_pi_mkQ (F := F) (b := b)).exists_linearEquiv_prod_of_projective
    (I).subtype_injective hs

/-- Projectivity of the ambient module is equivalent to projectivity
of the intersection at any surjective bound with projective target. -/
theorem projective_iff_intersectionStep :
    Projective R M ↔ Projective R I := by
  obtain ⟨e, he, _⟩ := exists_equiv_prod_of_surjective_diagonal hs
  constructor
  · intro h
    exact Projective.of_split (I).subtype (LinearMap.fst R (↥I) _ ∘ₗ e.toLinearMap)
      (by rw [he]; ext; simp)
  · intro h
    exact Projective.of_equiv e.symm

end Ring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Finite products of principal parts are flat for exhaustive
filtrations with flat earlier grades. -/
theorem flat_pi_quotient_of_flat_grades {ι : Type*} [Finite ι]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ j, F i j = ⊤)
    (hp : ∀ i, ∀ j < b i, Module.Flat R ((F i j).Subquotient (F i (j + 1)))) :
    Module.Flat R (∀ i, M ⧸ F i (b i)) := by
  have h (i : ι) := flat_quotient_of_flat_grades (ha i) (hex i) (hp i)
  infer_instance

/-- Flatness of the ambient module can be tested on a single surjective
bound as soon as the target of the diagonal is flat. -/
theorem flat_iff_intersectionStep {ι : Type*} (F : ι → ℤ → Submodule R M) (b : ι → ℤ)
    [Module.Flat R (∀ i, M ⧸ F i (b i))]
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (F i (b i)).mkQ)) :
    Module.Flat R M ↔ Module.Flat R (intersectionStep F b) := by
  have he := exact_subtype_pi_mkQ (F := F) (b := b)
  exact ⟨
    fun _ ↦ he.flat_left_of_injective_of_surjective (intersectionStep F b).subtype_injective hs,
    fun _ ↦ he.flat_of_injective_of_surjective (intersectionStep F b).subtype_injective hs⟩

end CommRing

end Submodule
