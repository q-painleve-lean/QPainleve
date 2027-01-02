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
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (.powers (X : R[X])) i x
  change (s : R[X]) • x = i y at hs
  have he (r : R[X]) : rescale q (algebraMap R[X] R⸨X⸩ r) =
      algebraMap R[X] R⸨X⸩ (σ r) := by
    rw [IsScalarTower.algebraMap_apply R[X] R⟦X⟧ R⸨X⸩,
      IsScalarTower.algebraMap_apply R[X] R⟦X⟧ R⸨X⸩, LaurentSeries.coe_algebraMap,
      rescale_coe, PowerSeries.rescale_algebraMap_polynomial]
  have hu := (laurentSeries_isUnit_algebraMap_X (R := R)).algebraMap_powers s
  apply (hu.map (rescale q)).smul_left_cancel.mp
  change rescale q (algebraMap R[X] R⸨X⸩ s) • _ = rescale q (algebraMap R[X] R⸨X⸩ s) • _
  rw [← map_smulₛₗ, he, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul,
    ← map_smul, ← map_smul, ← map_smulₛₗ, hs, h, puncturedExpansion_apply,
    puncturedExpansion_apply, rescaleLaurentCompletion_tmul, map_one, rescaleCompletion_of]

end LinearMap
