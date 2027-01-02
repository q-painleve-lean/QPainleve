/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Punctured
public import QPainleve.RingTheory.PowerSeries.PolynomialCompletion
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.AdicCompletion.BoundedQuotient
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.Algebra.Module.LocalizedModule.ChangeSource
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Localization.Module

/-! # Laurent expansions from completed polynomial modules -/

public noncomputable section

open scoped TensorProduct PowerSeries LaurentSeries Pointwise
open Polynomial AdicCompletion Submodule

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion
  Polynomial.compatibleSMul_powerSeriesModuleAdicCompletion

variable {R U W : Type*} [CommRing R] [AddCommGroup U] [Module R[X] U]
    [AddCommGroup W] [Module R[X] W]

local notation "z" => (X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "C" => AdicCompletion I U

/-- The Laurent series module obtained by inverting the coordinate
after completing a polynomial module at the origin. -/
abbrev QPainleve.puncturedCompletion (R U : Type*) [CommRing R] [AddCommGroup U] [Module R[X] U] :=
  R⸨X⸩ ⊗[R⟦X⟧] AdicCompletion (Ideal.span {(X : R[X])}) U

open QPainleve

local notation "V" => puncturedCompletion R U
local notation "g" => TensorProduct.mk R⟦X⟧ R⸨X⸩ C 1

local notation "ι" => LinearMap.restrictScalars R[X] (g)
local notation "p" => (PowerSeries.X : R⟦X⟧)

namespace QPainleve

variable (R U) in
/-- Puncturing the completion also inverts the original polynomial
coordinate on the underlying polynomial module. -/
theorem isLocalizedModule_puncturedCompletion :
    IsLocalizedModule (Submonoid.powers z) ι := by
  have : IsLocalizedModule (Submonoid.powers (algebraMap R[X] R⟦X⟧ z)) (g) := by
    rw [show algebraMap R[X] R⟦X⟧ z = p from coe_X]
    infer_instance
  exact IsLocalizedModule.restrictScalars_powers z (g)

/-- A regular parameter on the model suffices to embed its entire
completion into the punctured module. -/
theorem injective_mk_one_puncturedCompletion (hr : IsSMulRegular U (X : R[X])) :
    Function.Injective (g) := by
  let := isLocalizedModule_puncturedCompletion R U
  exact IsLocalizedModule.injective_of_isSMulRegular_powers ι hr.adicCompletion

/-- An injective map of polynomial modules whose image contains a power of
`X` times the target induces a Laurent-linear base change on completions. -/
theorem isBaseChange_mk_one_comp_adicCompletionMap {f : U →ₗ[R[X]] W} {k : ℕ}
    (hb : I ^ k • (⊤ : Submodule R[X] W) ≤ LinearMap.range f)
    (hf : Function.Injective f) :
    IsBaseChange R⸨X⸩
      ((TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I W) 1).comp
        (LinearMap.restrictScalars R⟦X⟧ (AdicCompletion.map I f))) := by
  let c := LinearMap.restrictScalars R⟦X⟧ (AdicCompletion.map I f)
  let gW := TensorProduct.mk R⟦X⟧ R⸨X⸩ (AdicCompletion I W) 1
  apply (isLocalizedModule_iff_isBaseChange (.powers p) R⸨X⸩ _).mp
  apply (IsLocalizedModule.comp_iff_bijective_localizedMap (.powers p) c gW).mpr
  apply LocalizedModule.bijective_map_of_smul_mem_range
    (show p ^ k ∈ Submonoid.powers p from ⟨k, rfl⟩)
  · intro y
    have he : p ^ k • y = z ^ k • y := by
      rw [← IsScalarTower.algebraMap_smul R⟦X⟧ (z ^ k), map_pow,
        show algebraMap R[X] R⟦X⟧ z = p from coe_X]
    change p ^ k • y ∈ LinearMap.range (AdicCompletion.map I f)
    rw [he]
    apply ker_eval_le_range_map hb
    apply pow_smul_top_le_ker_eval
    rw [Ideal.span_singleton_pow, mem_span_singleton_smul_top_iff]
    exact ⟨y, rfl⟩
  · intro x hx
    rw [(map_eq_zero_iff _ (map_injective_of_pow_smul_top_le_range hb hf)).mp hx, smul_zero]

end QPainleve

namespace LinearMap

attribute [local instance] isLocalizedModule_puncturedCompletion

variable (f : U →ₗ[R[X]] W) [IsLocalizedModule (Submonoid.powers (X : R[X])) f]

/-- The expansion on the punctured line induced by completion on a
polynomial model. In particular it is defined on sections with poles. -/
def puncturedExpansion : W →ₗ[R[X]] V :=
  IsLocalizedModule.map (.powers z) f ι (AdicCompletion.of I U)

@[simp] theorem puncturedExpansion_apply (x : U) :
    puncturedExpansion f (f x) = 1 ⊗ₜ[R⟦X⟧] AdicCompletion.of I U x :=
  IsLocalizedModule.map_apply (.powers z) f ι (AdicCompletion.of I U) x

/-- Compatibility with the completion map on the polynomial model
characterizes the punctured expansion uniquely. -/
theorem eq_puncturedExpansion {h : W →ₗ[R[X]] V}
    (hh : ∀ x : U, h (f x) = 1 ⊗ₜ[R⟦X⟧] AdicCompletion.of I U x) :
    h = puncturedExpansion f := by
  apply IsLocalizedModule.linearMap_ext (.powers z) f ι
  ext x
  exact (hh x).trans (puncturedExpansion_apply f x).symm

/-- An integral model recovers precisely its own image by pulling
back the lattice of series without poles. -/
@[simp] theorem comap_range_puncturedExpansion :
    (LinearMap.range ι).comap (puncturedExpansion f) = LinearMap.range f :=
  comap_range_localizedMap_of z f ι

variable [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) U)]

/-- The image of the original integral sections spans the completed lattice. -/
theorem span_image_puncturedExpansion_range_eq_range_mk_one :
    span R⟦X⟧ (puncturedExpansion f '' Set.range f) = LinearMap.range (g) := by
  rw [← Set.range_comp, show puncturedExpansion f ∘ f = (g) ∘ (AdicCompletion.of I U) by
    ext x; exact puncturedExpansion_apply f x,
    ← Submodule.span_range_eq_span_range_comp_of_span_eq_top (S := R⟦X⟧)
      (span_range_adicCompletionOf_eq_top_of_finite R U) (g),
    ← LinearMap.coe_range, Submodule.span_eq]

/-- The expansion spans on the punctured disc. No injectivity of the
completion map or finiteness of the original model is needed. -/
theorem span_range_puncturedExpansion_eq_top :
    span R⸨X⸩ (Set.range (puncturedExpansion f)) = ⊤ := by
  refine top_unique (ge_of_eq (span_eq_top_of_isLocalizedModule R⸨X⸩
    (.powers p) (g) (span_range_adicCompletionOf_eq_top_of_finite R U)) |>.trans (span_mono ?_))
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨f x, puncturedExpansion_apply f x⟩

end LinearMap
