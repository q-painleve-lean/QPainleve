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
import TauCeti.Algebra.Module.LocalizedModule.ChangeSource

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
  have : IsLocalizedModule (.powers (X : R[X])) (LinearMap.id : W →ₗ[R[X]] W) :=
    ⟨IsLocalizedModule.map_units i, fun w ↦ ⟨(w, 1), one_smul _ _⟩, fun h ↦ ⟨1, congrArg _ h⟩⟩
  have hi : Function.Bijective (LocalizedModule.map (.powers (X : R[X])) i) :=
    (IsLocalizedModule.comp_iff_bijective_localizedMap (.powers (X : R[X])) i
      (LinearMap.id : W →ₗ[R[X]] W)).mp (by simpa only [id_comp] using ‹IsLocalizedModule _ i›)
  have hEq : a = b := (IsLocalizedModule.bijective_semilinearPrecomp_of_bijective_smul
    (.powers (X : R[X])) i σ hi fun s ↦ by
      have hu := ((laurentSeries_isUnit_algebraMap_X (R := R)).algebraMap_powers s).map (rescale q)
      rw [he] at hu
      have hsmul : (fun z : puncturedCompletion R V ↦ σ s • z) =
          fun z : puncturedCompletion R V ↦ hu.unit • z := by
        ext z
        rw [Units.smul_def, hu.unit_spec, IsScalarTower.algebraMap_smul]
      rw [hsmul]
      exact (MulAction.toPerm (β := puncturedCompletion R V) hu.unit).bijective).injective <| by
    ext y
    simp only [a, b, comp_apply, hres, puncturedExpansion_apply, h,
      rescaleLaurentCompletion_tmul, map_one, rescaleCompletion_of]
  simpa only [a, b, comp_apply, hres] using LinearMap.congr_fun hEq x

end LinearMap
