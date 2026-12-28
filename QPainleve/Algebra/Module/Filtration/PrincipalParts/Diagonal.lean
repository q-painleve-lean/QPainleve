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

include ha hex hp in
/-- The module of principal parts at a tuple of levels is projective
for a finite collection of exhaustive filtrations. -/
theorem projective_pi_quotient_of_projective_grades [Finite ι] :
    Projective R (∀ i, M ⧸ F i (b i)) := by
  have h (i : ι) := projective_quotient_of_projective_grades (ha i) (hex i) (hp i)
  infer_instance

variable (H : ι → Submodule R M) [Projective R (∀ i, M ⧸ H i)]
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (H i).mkQ))

local notation "I" => (⨅ i, H i)
local notation "D" => (LinearMap.pi fun i ↦ mkQ (H i))

include hs

/-- A surjective diagonal splits, with first summand the specified
intersection and projection to the second summand the diagonal itself. -/
theorem exists_equiv_prod_of_surjective_diagonal :
    ∃ e : M ≃ₗ[R] ↥I × (∀ i, M ⧸ H i),
      (I).subtype = e.symm.toLinearMap ∘ₗ LinearMap.inl R (↥I) (∀ i, M ⧸ H i) ∧
      D = LinearMap.snd R (↥I) (∀ i, M ⧸ H i) ∘ₗ e.toLinearMap :=
  (exact_subtype_pi_mkQ H).exists_linearEquiv_prod_of_projective
    (I).subtype_injective hs

/-- Projectivity of the ambient module is equivalent to projectivity
of the intersection for a surjective diagonal with projective target. -/
theorem projective_iff_iInf_of_surjective_diagonal :
    Projective R M ↔ Projective R ↥I := by
  have : Projective R (LinearMap.range D) := by
    rw [range_eq_top.mpr hs]
    exact Projective.of_equiv Submodule.topEquiv.symm
  have he := (LinearMap.exact_iff.mp (exact_subtype_pi_mkQ H))
  rw [range_subtype] at he
  rw [← he]
  exact LinearMap.projective_iff_projective_ker_of_projective_range D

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

/-- Flatness of the ambient module can be tested on a surjective
diagonal as soon as the target of the diagonal is flat. -/
theorem flat_iff_iInf_of_surjective_diagonal {ι : Type*} (H : ι → Submodule R M)
    [Module.Flat R (∀ i, M ⧸ H i)]
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (H i).mkQ)) :
    Module.Flat R M ↔ Module.Flat R ↥(⨅ i, H i) := by
  have he := exact_subtype_pi_mkQ H
  exact ⟨
    fun _ ↦ he.flat_left_of_injective_of_surjective (⨅ i, H i).subtype_injective hs,
    fun _ ↦ he.flat_of_injective_of_surjective (⨅ i, H i).subtype_injective hs⟩

end CommRing

end Submodule
