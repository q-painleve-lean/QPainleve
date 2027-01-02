/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Rescale.Completion
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Punctured
import QPainleve.RingTheory.LaurentSeries.Polynomial.Variable
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-! # Naturality of punctured expansions under rescaling -/

public section

open scoped TensorProduct LaurentSeries PowerSeries
open Polynomial QPainleve TauCeti.LaurentSeries

namespace LinearMap

variable {R U V W T : Type*} [CommRing R] [AddCommGroup U] [Module R[X] U]
    [AddCommGroup V] [Module R[X] V] [AddCommGroup W] [Module R[X] W]
    [AddCommGroup T] [Module R[X] T] {q : Rˣ}
    (i : U →ₗ[R[X]] W) (j : V →ₗ[R[X]] T)
    [IsLocalizedModule (Submonoid.powers (X : R[X])) i]
    [IsLocalizedModule (Submonoid.powers (X : R[X])) j]

local notation "σ" => AlgHom.toRingHom (aeval (R := R) (C (q : R) * X))

/-- A square of rescaling maps on polynomial models and their localizations
also commutes after expanding arbitrary sections, including those with poles. -/
theorem rescaleLaurentCompletion_puncturedExpansion
    (f : U →ₛₗ[σ] V) (g : W →ₛₗ[σ] T) (h : ∀ x, g (i x) = j (f x)) (x : W) :
    f.rescaleLaurentCompletion (i.puncturedExpansion x) = j.puncturedExpansion (g x) := by
  have he (r : R[X]) : rescale q (algebraMap R[X] R⸨X⸩ r) =
      algebraMap R[X] R⸨X⸩ (σ r) := by
    rw [IsScalarTower.algebraMap_apply R[X] R⟦X⟧ R⸨X⸩,
      IsScalarTower.algebraMap_apply R[X] R⟦X⟧ R⸨X⸩, LaurentSeries.coe_algebraMap,
      rescale_coe, PowerSeries.rescale_algebraMap_polynomial]
  let a : W →ₛₗ[σ] puncturedCompletion R V :=
    (f.rescaleLaurentCompletion.restrictScalarsₛₗ (τ := σ) he).comp i.puncturedExpansion
  let b : W →ₛₗ[σ] puncturedCompletion R V := j.puncturedExpansion.comp g
  have hres (z) : (f.rescaleLaurentCompletion.restrictScalarsₛₗ (τ := σ) he) z =
      f.rescaleLaurentCompletion z := restrictScalarsₛₗ_apply he _ z
  have hgoal : a x = b x := by
    obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (.powers (X : R[X])) i x
    change (s : R[X]) • x = i y at hs
    have hu := ((laurentSeries_isUnit_algebraMap_X (R := R)).algebraMap_powers s).map (rescale q)
    apply hu.smul_left_cancel.mp
    change rescale q (algebraMap R[X] R⸨X⸩ s) • a x = rescale q (algebraMap R[X] R⸨X⸩ s) • b x
    rw [he, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul,
      ← map_smulₛₗ, ← map_smulₛₗ, hs]
    simp only [a, b, comp_apply, hres, puncturedExpansion_apply, h,
      rescaleLaurentCompletion_tmul, map_one, rescaleCompletion_of]
  simpa only [a, b, comp_apply, hres] using hgoal

end LinearMap
