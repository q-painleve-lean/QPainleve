/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Span
public import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange
import QPainleve.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.Spectrum.Prime.Rank.Surjective

/-! # Detecting equality of denominators by ranks of subquotients

Passing to the spans of two images and then enlarging the denominator
are two successive surjections after scalar extension. If their composite
preserves rank between finite flat modules, neither step has a kernel.
There is no flatness hypothesis on the intermediate subquotient.
-/

public section

open Function LinearMap Module

namespace Submodule

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {P Q : Submodule R M} {U V : Submodule S N}
    [Module.Finite R (P.Subquotient Q)] [Module.Flat R (P.Subquotient Q)]

/-- Suppose the numerator spans and the denominator maps into the target
denominator. For a flat target subquotient the source ranks are bounded by
the target ranks exactly when the denominator spans inside the numerator
and the subquotient of spans realizes base change. Only closed points of
the target need to be tested. Neither pair needs to be nested. -/
theorem rankAtStalk_subquotient_le_iff_of_span_image_eq [Module.Flat S (U.Subquotient V)]
    (hp : span S (f '' P) = U) (hq : span S (f '' Q) ≤ V) :
    (∀ (m : Ideal S) [m.IsMaximal],
      rankAtStalk (P.Subquotient Q) (PrimeSpectrum.comap (algebraMap R S) ⟨m, inferInstance⟩) ≤
        rankAtStalk (U.Subquotient V) ⟨m, inferInstance⟩) ↔
      U ⊓ V ≤ span S (f '' Q) ∧ IsBaseChange S (toSpanSubquotient S f P Q) := by
  subst U
  let g := toSpanSubquotient S f P Q
  let π := Subquotient.map (p := span S (f '' P)) (p' := span S (f '' P))
    (q := span S (f '' Q)) (q' := V) LinearMap.id le_rfl hq
  have hs : Surjective π := (Subquotient.map_surjective_iff ..).mpr (by
    rw [Submodule.map_id]
    exact le_sup_left)
  have hg : span S (Set.range g) = ⊤ := span_range_toSpanSubquotient ..
  have hπ : Bijective π ↔ span S (f '' P) ⊓ V ≤ span S (f '' Q) := by
    rw [Bijective, and_iff_left hs, Subquotient.map_injective_iff, comap_id]
  let ψ := (π.restrictScalars R).comp g
  have he : span S (Set.range ψ) = ⊤ := by
    rw [show Set.range ψ = π '' Set.range g from Set.range_comp π g]
    exact span_image_eq_top_of_surjective hg hs
  have hψ : Surjective (ψ.liftBaseChange S) := by
    rwa [← LinearMap.range_eq_top, range_liftBaseChange, LinearMap.coe_range]
  have := Module.Finite.of_surjective _ hψ
  rw [and_comm, ← hπ, ← IsBaseChange.comp_iff_of_span_range_eq_top hg,
    IsBaseChange.iff_span_range_eq_top_and_rankAtStalk_eq, and_iff_right he]
  refine forall_congr' fun m ↦ forall_congr' fun _ ↦ ?_
  have h := rankAtStalk_le_of_surjective _ hψ ⟨m, inferInstance⟩
  rw [rankAtStalk_baseChange] at h
  exact ⟨fun h' ↦ le_antisymm h h', fun e ↦ e.ge⟩

end Submodule
