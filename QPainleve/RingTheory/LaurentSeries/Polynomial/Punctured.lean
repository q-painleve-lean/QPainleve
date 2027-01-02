/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Punctured
public import QPainleve.RingTheory.PowerSeries.PolynomialCompletion
public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.AdicCompletion.Span
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.PowerSeries.Jacobson
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.BaseChange

/-! # Laurent expansions from completed polynomial modules -/

public noncomputable section

open scoped TensorProduct PowerSeries LaurentSeries Pointwise
open Polynomial AdicCompletion Submodule

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion

namespace QPainleve

variable {R U W : Type*} [CommRing R] [AddCommGroup U] [Module R[X] U]
    [AddCommGroup W] [Module R[X] W]

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "C" => AdicCompletion I U

/-- The Laurent series module obtained by inverting the coordinate
after completing a polynomial module at the origin. -/
abbrev puncturedCompletion (R U : Type*) [CommRing R] [AddCommGroup U] [Module R[X] U] :=
  R⸨X⸩ ⊗[R⟦X⟧] AdicCompletion (Ideal.span {(X : R[X])}) U

local notation "V" => puncturedCompletion R U
local notation "g" => TensorProduct.mk R⟦X⟧ R⸨X⸩ C 1

local notation "ι" => LinearMap.restrictScalars R[X] (g)
local notation "p" => (PowerSeries.X : R⟦X⟧)

variable (R U) in
/-- Puncturing the completion also inverts the original polynomial
coordinate on the underlying polynomial module. -/
theorem isLocalizedModule_puncturedCompletion :
    IsLocalizedModule (Submonoid.powers z) ι := by
  have : IsLocalizedModule (Submonoid.powers (algebraMap R[X] R⟦X⟧ z)) (g) := by
    rw [show algebraMap R[X] R⟦X⟧ z = p from coe_X]
    infer_instance
  exact IsLocalizedModule.restrictScalars_powers z (g)

attribute [local instance] isLocalizedModule_puncturedCompletion

variable (f : U →ₗ[R[X]] W) [IsLocalizedModule (Submonoid.powers (X : R[X])) f]

/-- The expansion on the punctured line induced by completion on a
polynomial model. In particular it is defined on sections with poles. -/
def puncturedExpansion : W →ₗ[R[X]] V :=
  IsLocalizedModule.map (.powers z) f ι (of I U)

@[simp] theorem puncturedExpansion_apply (x : U) :
    puncturedExpansion f (f x) = 1 ⊗ₜ[R⟦X⟧] of I U x :=
  IsLocalizedModule.map_apply (.powers z) f ι (of I U) x

/-- The coefficient ring actions agree through the polynomial ring. -/
theorem isScalarTower_puncturedCompletion (R U : Type*) [CommRing R] [AddCommGroup U]
    [Module R[X] U] : IsScalarTower R R[X] (puncturedCompletion R U) :=
  .to₁₂₄ R R[X] R⟦X⟧ (puncturedCompletion R U)

/-- An integral model recovers precisely its own image by pulling
back the lattice of series without poles. -/
@[simp] theorem comap_range_puncturedExpansion :
    (LinearMap.range ι).comap (puncturedExpansion f) = LinearMap.range f :=
  comap_range_localizedMap_of z f ι

/-- A regular parameter on the model suffices to embed its entire
completion into the punctured module. -/
theorem injective_mk_one_puncturedCompletion (hr : IsSMulRegular U (X : R[X])) :
    Function.Injective (g) :=
  IsLocalizedModule.injective_of_isSMulRegular_powers ι hr.adicCompletion

/-- The obstruction to injectivity is the non-separated part of the model. -/
theorem ker_puncturedExpansion (hr : IsSMulRegular U (X : R[X])) :
    LinearMap.ker (puncturedExpansion f) =
      (⨅ n : ℕ, I ^ n • (⊤ : Submodule R[X] U)).map f :=
  ker_localizedMap_of z f ι hr

variable [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) U)]

/-- Original sections generate the completion as soon as the completion
itself is finite. -/
theorem span_range_adicCompletion_of_powerSeries (R U : Type*) [CommRing R]
    [AddCommGroup U] [Module R[X] U]
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) U)] :
    span R⟦X⟧ (Set.range (of (Ideal.span {(X : R[X])}) U)) = ⊤ := by
  apply span_range_of_eq_top_of_finite (fg_span_singleton _) U
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
    show algebraMap R[X] R⟦X⟧ (X : R[X]) = PowerSeries.X from coe_X]
  simp [PowerSeries.mem_jacobson_iff]

/-- The image of the original integral sections spans the completed lattice. -/
theorem span_image_range_puncturedExpansion :
    span R⟦X⟧ (puncturedExpansion f '' Set.range f) = LinearMap.range (g) := by
  rw [← Set.range_comp, show puncturedExpansion f ∘ f = (g) ∘ (of I U) by
    ext x; exact puncturedExpansion_apply f x, Set.range_comp, ← Submodule.map_span,
    span_range_adicCompletion_of_powerSeries, Submodule.map_top]

/-- The expansion spans on the punctured disc. No injectivity of the
completion map or finiteness of the original model is needed. -/
theorem span_range_puncturedExpansion :
    span R⸨X⸩ (Set.range (puncturedExpansion f)) = ⊤ := by
  refine top_unique (ge_of_eq (span_eq_top_of_isLocalizedModule R⸨X⸩
    (.powers p) (g) (span_range_adicCompletion_of_powerSeries R U)) |>.trans (span_mono ?_))
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨f x, puncturedExpansion_apply f x⟩

variable [Module.Projective R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) U)]

variable (R U) in
/-- The projective lattice on the punctured disc defined by the
completed model. Projectivity is only required after completion. -/
def puncturedCompletionLattice : TauCeti.ProjectiveLattice R⟦X⟧ R⸨X⸩ V where
  toSubmodule := LinearMap.range (g)
  fg := Submodule.fg_range _
  projective := Module.Projective.of_equiv (LinearEquiv.ofInjective _
    (IsLocalizedModule.injective_of_isSMulRegular_powers (r := p) (g)
      (Module.Flat.isSMulRegular_of_nonZeroDivisors MvPowerSeries.X_mem_nonZeroDivisors)))
  span_eq_top := by
    simpa only [Set.image_univ, LinearMap.coe_range] using
      span_eq_top_of_isLocalizedModule R⸨X⸩ (.powers p) (g) span_univ

@[simp] theorem toSubmodule_puncturedCompletionLattice :
    (puncturedCompletionLattice R U).toSubmodule = LinearMap.range (g) := by rfl

/-- Membership in the projective lattice is detected on the original
model, even when the map to the completion has a kernel. -/
@[simp] theorem puncturedExpansion_mem_puncturedCompletionLattice (x : W) :
    puncturedExpansion f x ∈ puncturedCompletionLattice R U ↔ x ∈ LinearMap.range f :=
  SetLike.ext_iff.mp (comap_range_puncturedExpansion f) x

end QPainleve
