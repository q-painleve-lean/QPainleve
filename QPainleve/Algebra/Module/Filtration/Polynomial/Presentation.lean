/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.ExhaustiveShift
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
    (hw : Monotone W) (hex : ⨆ i, W i = ⊤)
    (hs : ∀ i, (W (i + 1)).comap (Algebra.lsmul R R M (X : R[X])) = W i)
    (he : Function.Exact (Algebra.lsmul R R M (X : R[X])) f)
    (hf : Function.Surjective (f.comp (W 0).subtype))

include hw hex hs he hf

/-- The initial step generates as a polynomial module if it covers the shift
cokernel and inverse images under the shift lower each later step by one. -/
theorem span_polynomial_eq_top_of_exhaustive_shift : span R[X] (W 0 : Set M) = ⊤ := by
  have hp := Polynomial.span_eq_top_of_exhaustive (v := fun x : W 0 ↦ x.val) hex
  have hr : Set.range (fun x : W 0 ↦ x.val) = (W 0 : Set M) := Subtype.range_coe
  rw [hr] at hp
  have h : W 0 ≤ (span R[X] (W 0 : Set M)).restrictScalars R := fun _ hx ↦ subset_span hx
  have hl : (W 0).map f = ⊤ := by
    rw [← range_subtype (W 0), ← range_comp, range_eq_top]
    exact hf
  exact hp h fun i ↦
    (sup_map_eq_of_exact (hw (Nat.zero_le _)) (hs i) he (le_top.trans hl.ge)).ge.trans
    (sup_le_sup_right h _)

/-- For a finitely presented initial step, the polynomial module is finitely
presented precisely when the shift cokernel is finitely presented over the
coefficient ring. Only the shift itself is required to be injective. -/
theorem finitePresentation_iff_of_exhaustive_shift [Module.FinitePresentation R (W 0)]
    (hi : Function.Injective (Algebra.lsmul R R M (X : R[X]))) :
    Module.FinitePresentation R[X] M ↔ Module.FinitePresentation R N := by
  let T := Algebra.lsmul R R M (X : R[X])
  have hu : (W 0).comap T ≤ W 0 := (comap_mono (hw (Nat.zero_le 1))).trans (hs 0).le
  let d := T.restrict (p := (W 0).comap T) (q := W 0) fun _ hx ↦ hx
  have hd : Function.Injective d := LinearMap.injective_restrict hi _
  have hker : LinearMap.ker (f.comp (W 0).subtype) = LinearMap.range d :=
    (he.restrict_of_comap_eq (Q := W 0) rfl).linearMap_ker_eq
  rw [finitePresentation_polynomial_iff hu
    (span_polynomial_eq_top_of_exhaustive_shift hw hex hs he hf),
    ← Module.FinitePresentation.fg_ker_iff _ hf, hker, ← Module.Finite.iff_fg,
    ← Module.Finite.iff_fg, Module.Finite.equiv_iff (LinearEquiv.ofInjective d hd)]

end Submodule
