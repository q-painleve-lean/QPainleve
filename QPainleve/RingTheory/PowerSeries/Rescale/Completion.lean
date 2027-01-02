/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Semilinear
public import QPainleve.RingTheory.PowerSeries.PolynomialCompletion
public import QPainleve.RingTheory.PowerSeries.Rescale.Basic
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-!
# Rescaling the coordinate on completed polynomial modules

A map semilinear for the substitution `X ↦ q X` extends uniquely to a
map semilinear for rescaling power series. The extension is computed
at every precision and only needs `q` to be a unit for invertibility.
-/

public noncomputable section

open scoped PowerSeries
open Polynomial AdicCompletion

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion

namespace Polynomial

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]
    [AddCommGroup N] [Module R[X] N]

local notation "I" => Ideal.span (singleton (X : R[X]) : Set R[X])
local notation "σ(" q ")" => AlgHom.toRingHom (aeval (R := R) (C q * X))

variable {q : R} (f : M →ₛₗ[(aeval (R := R) (C q * X)).toRingHom] N)

local notation "F" => mapₛₗ (map_span_X_le_of_rescale q) f

/-- The semilinear map on completions over the power series ring. -/
def rescaleCompletion : AdicCompletion I M →ₛₗ[PowerSeries.rescale q] AdicCompletion I N where
  toAddHom := (F).toAddHom
  map_smul' p x := by
    change F (p • x) = PowerSeries.rescale q p • F x
    apply AdicCompletion.ext
    intro n
    rw [mapₛₗ_val_apply, powerSeriesModuleAdicCompletion_smul, smul_eval,
      val_adicCompletionEquivPowerSeries_symm, powerSeriesModuleAdicCompletion_smul,
      smul_eval, val_adicCompletionEquivPowerSeries_symm, PowerSeries.trunc_rescale,
      mapₛₗ_val_apply]
    rw [comp_eq_aeval]
    exact map_smulₛₗ (Submodule.mapQ _ _ f
      (Submodule.pow_smul_top_le_comap_pow_smul_topₛₗ (map_span_X_le_of_rescale q) f n))
      (PowerSeries.trunc n p) (x.val n)

@[simp] theorem rescaleCompletion_of (x : M) :
    rescaleCompletion f (of I M x) = of I N (f x) := mapₛₗ_of _ f x

/-- Semilinearity over power series and the values on the original
module characterize the extension uniquely. -/
theorem eq_rescaleCompletion_iff
    (g : AdicCompletion I M →ₛₗ[PowerSeries.rescale q] AdicCompletion I N) :
    g = rescaleCompletion f ↔ ∀ x, g (of I M x) = of I N (f x) := by
  refine ⟨fun h x ↦ h.symm ▸ rescaleCompletion_of f x, fun h ↦ ?_⟩
  have H : g.restrictScalarsₛₗ (τ := σ(q)) (PowerSeries.rescale_algebraMap_polynomial q) =
      F := by
    apply semilinearMap_ext (map_span_X_le_of_rescale q) (Submodule.fg_span_singleton _)
    intro x
    rw [LinearMap.restrictScalarsₛₗ_apply, h, mapₛₗ_of]
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun H x
  rw [LinearMap.restrictScalarsₛₗ_apply] at hx
  exact hx

/-- A commuting square with linear sides remains commutative after
completion at the parameter. -/
theorem rescaleCompletion_map {U V : Type*} [AddCommGroup U] [Module R[X] U]
    [AddCommGroup V] [Module R[X] V] (g : U →ₛₗ[σ(q)] V) (u : M →ₗ[R[X]] U) (v : N →ₗ[R[X]] V)
    (he : ∀ x, g (u x) = v (f x)) (x : AdicCompletion I M) :
    rescaleCompletion g (AdicCompletion.map I u x) =
      AdicCompletion.map I v (rescaleCompletion f x) := by
  have H : g.comp u = v.comp f := LinearMap.ext he
  have hi : (I).map (RingHom.id R[X]) ≤ I := by simp
  have hg := mapₛₗ_comp hi u (map_span_X_le_of_rescale q) g
  have hf := mapₛₗ_comp (map_span_X_le_of_rescale q) f hi v
  rw [H] at hg
  have hc := LinearMap.congr_fun (hg.trans hf.symm) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapₛₗ_eq_map, mapₛₗ_eq_map] at hc
  exact hc

private theorem rescale_comp_eq_id (a b : R) (h : a * b = 1) :
    (σ(b)).comp σ(a) = RingHom.id R[X] := by
  apply Polynomial.ringHom_ext
  · intro c
    change aeval (C b * X) (aeval (C a * X) (C c)) = C c
    simp
  · change aeval (C b * X) (aeval (C a * X) X) = X
    rw [aeval_X, map_mul, aeval_C, aeval_X, ← mul_assoc, algebraMap_eq, ← map_mul, h,
      map_one, one_mul]

/-- Bijective maps stay bijective upon completion for a unit rescaling. -/
theorem bijective_rescaleCompletion (hq : IsUnit q) (hf : Function.Bijective f) :
    Function.Bijective (rescaleCompletion f) := by
  obtain ⟨b, hb, hb'⟩ := isUnit_iff_exists.mp hq
  let : RingHomInvPair σ(q) σ(b) :=
    ⟨rescale_comp_eq_id q b hb, rescale_comp_eq_id b q hb'⟩
  exact bijective_mapₛₗ (map_span_X_le_of_rescale q) f (map_span_X_le_of_rescale b) hf

end Polynomial
