/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Exact.Restrict
public import QPainleve.RingTheory.Polynomial.Presentation
import QPainleve.RingTheory.Polynomial.ModuleBasis
import TauCeti.LinearAlgebra.LinearMap.Ker

/-! # Polynomial presentations from an exhaustive shift filtration -/

public section

open Polynomial LinearMap

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module R[X] M] [IsScalarTower R R[X] M]
    {W : ℕ → Submodule R M} {f : M →ₗ[R] N}
    (hw : ∀ i, W 0 ≤ W i) (hex : ⨆ i, W i = ⊤)
    (hs : ∀ i, (W (i + 1)).comap (Algebra.lsmul R R M (X : R[X])) ≤ W i)
    (he : Function.Exact (Algebra.lsmul R R M (X : R[X])) f)

include hw hex hs he

/-- The initial step generates as a polynomial module if it lifts the whole
image of the second map and inverse images under the shift lower each later step by one. -/
theorem span_polynomial_eq_top_of_exhaustive_shift (hl : LinearMap.range f ≤ (W 0).map f) :
    span R[X] (W 0 : Set M) = ⊤ := by
  have hp := Polynomial.span_eq_top_of_exhaustive (v := fun x : W 0 ↦ x.val) hex
  have hr : Set.range (fun x : W 0 ↦ x.val) = (W 0 : Set M) := Subtype.range_coe
  rw [hr] at hp
  have h : W 0 ≤ (span R[X] (W 0 : Set M)).restrictScalars R := fun _ hx ↦ subset_span hx
  exact hp h fun i ↦
    (sup_map_eq_of_exact (hw (i + 1)) rfl he (map_le_range.trans hl)).ge.trans
      (sup_le_sup h (map_mono (hs i)))

/-- For a finitely presented initial step, the polynomial module is finitely
presented precisely when the shift cokernel is finitely presented over the
coefficient ring. Only the shift itself is required to be injective. -/
theorem finitePresentation_iff_of_exhaustive_shift [Module.FinitePresentation R (W 0)]
    (hf : Function.Surjective (f.comp (W 0).subtype))
    (hi : Function.Injective (Algebra.lsmul R R M (X : R[X]))) :
    Module.FinitePresentation R[X] M ↔ Module.FinitePresentation R N := by
  let T := Algebra.lsmul R R M (X : R[X])
  have hu : (W 0).comap T ≤ W 0 := (comap_mono (hw 1)).trans (hs 0)
  let d := T.restrict (p := (W 0).comap T) (q := W 0) fun _ hx ↦ hx
  have hd : Function.Injective d := LinearMap.injective_restrict hi _
  have hker : LinearMap.ker (f.comp (W 0).subtype) = LinearMap.range d :=
    (he.restrict_of_comap_eq (Q := W 0) rfl).linearMap_ker_eq
  have hl : LinearMap.range f ≤ (W 0).map f := by
    rw [← range_subtype (W 0), ← range_comp, range_eq_top.mpr hf]
    exact le_top
  rw [finitePresentation_polynomial_iff hu
    (span_polynomial_eq_top_of_exhaustive_shift hw hex hs he hl),
    ← Module.FinitePresentation.fg_ker_iff _ hf, hker, ← Module.Finite.iff_fg,
    ← Module.Finite.iff_fg, Module.Finite.equiv_iff (LinearEquiv.ofInjective d hd)]

end Submodule
