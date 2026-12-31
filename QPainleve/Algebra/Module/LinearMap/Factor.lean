/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-! # Semilinear factorization through an injection -/

public section

namespace LinearMap

variable {R S T M N P : Type*} [Semiring R] [Semiring S] [Semiring T]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module S N] [Module T P]
    (ρ : R →+* S) {τ : S →+* T} {σ : R →+* T} [RingHomCompTriple ρ τ σ]
    (f : M →ₛₗ[σ] P) (i : N →ₛₗ[τ] P)

/-- Semilinear factorization through an injection is detected on the
underlying ranges, even when the ring maps are not surjective. -/
theorem existsUnique_comp_eq_iff_range_subset (hi : Function.Injective i) :
    (∃! g : M →ₛₗ[ρ] N, i.comp g = f) ↔ Set.range f ⊆ Set.range i := by
  rw [hi.injective_linearMapComp_left.existsUnique_iff_exists,
    Set.range_subset_range_iff_exists_comp]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, h⟩
    have hg (x) : i (g x) = f x := congrFun h.symm x
    let l : M →ₛₗ[ρ] N :=
      { toFun := g
        map_add' := fun x y ↦ hi (by rw [hg, map_add, map_add, hg, hg])
        map_smul' := fun a x ↦ hi (by
          rw [hg, map_smulₛₗ, map_smulₛₗ, RingHomCompTriple.comp_apply, hg]) }
    exact ⟨l, LinearMap.ext hg⟩

/-- Two semilinear injections with the same range are related by a
unique semilinear bijection over the specified scalar map. -/
theorem existsUnique_bijective_comp_eq_iff_range_eq (hi : Function.Injective i)
    (hf : Function.Injective f) :
    (∃! g : M →ₛₗ[ρ] N, Function.Bijective g ∧ i.comp g = f) ↔
      Set.range f = Set.range i := by
  constructor
  · rintro ⟨g, ⟨hg, rfl⟩, -⟩
    exact hg.2.range_comp i
  · intro h
    obtain ⟨g, hg, hu⟩ := (existsUnique_comp_eq_iff_range_subset ρ f i hi).mpr h.le
    subst f
    refine ⟨g, ⟨⟨Function.Injective.of_comp hf, ?_⟩, rfl⟩, fun g' h' ↦ hu g' h'.2⟩
    intro y
    obtain ⟨x, hx⟩ := h.ge (Set.mem_range_self y)
    exact ⟨x, hi hx⟩

end LinearMap
