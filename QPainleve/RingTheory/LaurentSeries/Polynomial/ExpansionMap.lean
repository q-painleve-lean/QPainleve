/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Polynomial.Punctured

/-! # Extending morphisms from a polynomial model to its punctured completion -/

public section

open scoped TensorProduct PowerSeries LaurentSeries
open Polynomial QPainleve

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion
  Polynomial.compatibleSMul_powerSeriesModuleAdicCompletion
  isLocalizedModule_puncturedCompletion

namespace LinearMap

variable {R U V W T : Type*} [CommRing R] [AddCommGroup U] [Module R[X] U]
    [AddCommGroup V] [Module R[X] V] [AddCommGroup W] [Module R[X] W]
    [AddCommGroup T] [Module R[X] T]
    (i : U →ₗ[R[X]] W) (j : V →ₗ[R[X]] T)
    [IsLocalizedModule (Submonoid.powers (X : R[X])) i]
    [IsLocalizedModule (Submonoid.powers (X : R[X])) j]

local notation "I" => Ideal.span (singleton (X : R[X]) : Set R[X])
local notation "A(" M ")" => AdicCompletion I M
local notation "E(" M ")" => puncturedCompletion R M
local notation "ι(" M ")" => TensorProduct.mk R⟦X⟧ R⸨X⸩ A(M) 1

/-- A map of localized modules that extends a map on the models induces
a unique Laurent-linear map on the punctured completions. Only the
source expansion is required to span. -/
theorem existsUnique_comp_puncturedExpansion
    (hsp : Submodule.span R⸨X⸩ (Set.range i.puncturedExpansion) = ⊤)
    (f : U →ₗ[R[X]] V) (g : W →ₗ[R[X]] T)
    (h : ∀ x, g (i x) = j (f x)) :
    ∃! p : E(U) →ₗ[R⸨X⸩] E(V), ∀ x, p (i.puncturedExpansion x) = j.puncturedExpansion (g x) := by
  let p := ((AdicCompletion.map I f).restrictScalars R⟦X⟧).baseChange R⸨X⸩
  have he : (p.restrictScalars R[X]).comp i.puncturedExpansion = j.puncturedExpansion.comp g := by
    apply IsLocalizedModule.linearMap_ext (.powers (X : R[X])) i
      ((ι(V)).restrictScalars R[X])
    ext x
    simp only [comp_apply, restrictScalars_apply, h, puncturedExpansion_apply, p,
      baseChange_tmul, AdicCompletion.map_of]
  refine ⟨p, fun x ↦ LinearMap.congr_fun he x, fun q hq ↦ ?_⟩
  apply LinearMap.ext_on_range hsp
  intro x
  exact (hq x).trans (LinearMap.congr_fun he x).symm

end LinearMap
