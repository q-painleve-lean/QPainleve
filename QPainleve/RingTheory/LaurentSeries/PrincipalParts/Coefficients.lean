/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.BaseChange
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.RingTheory.Localization.BaseChange

/-! # Comparing Laurent principal parts across coefficient rings -/

public section

open scoped PowerSeries LaurentSeries
open Submodule

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R⸨X⸩ S⸨X⸩] [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]

/-- Changing the power series ring and inverting the parameter commute. -/
theorem Algebra.isPushout_laurentSeries :
    Algebra.IsPushout R⟦X⟧ S⟦X⟧ R⸨X⸩ S⸨X⸩ := by
  let T := Submonoid.powers (PowerSeries.X : R⟦X⟧)
  have : IsLocalization (Algebra.algebraMapSubmonoid S⟦X⟧ T) S⸨X⸩ := by
    unfold T
    rw [Algebra.algebraMapSubmonoid_powers, PowerSeries.algebraMap_X]
    exact LaurentSeries.of_powerSeries_localization
  exact Algebra.isPushout_of_isLocalization T _ _ _

namespace IsBaseChange

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [Module R⟦X⟧ N] [Module R⸨X⸩ N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower R⟦X⟧ S⟦X⟧ N]
    [IsScalarTower R⟦X⟧ R⸨X⸩ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N] [IsScalarTower R⸨X⸩ S⸨X⸩ N]

/-- On punctured modules, Laurent scalar extension is equivalent to
power series scalar extension of the restricted map. -/
theorem restrictScalars_powerSeries_iff (f : M →ₗ[R⸨X⸩] N) :
    IsBaseChange S⟦X⟧ (f.restrictScalars R⟦X⟧) ↔ IsBaseChange S⸨X⸩ f := by
  have := Algebra.isPushout_laurentSeries (R := R) (S := S)
  have : Algebra.IsPushout R⟦X⟧ R⸨X⸩ S⟦X⟧ S⸨X⸩ := .symm inferInstance
  exact ⟨of_restrictScalars (TensorProduct.isBaseChange _ _ _).restrictScalars_of_isPushout,
    fun hf ↦ hf.restrictScalars_of_isPushout⟩

variable [Module R M] [IsScalarTower R R⟦X⟧ M] [Module R N] [Module S N]
    [IsScalarTower R S N] [IsScalarTower R R⟦X⟧ N] [IsScalarTower R S⟦X⟧ N]
    [IsScalarTower S S⟦X⟧ N] {f : M →ₗ[R⸨X⸩] N}
    {P : Submodule R⟦X⟧ M} {Q : Submodule S⟦X⟧ N}

/-- After extending the punctured module, the induced map of principal
parts is a coefficient extension exactly when the original lattice
generates the new lattice over the new power series ring. The source
lattice need only span, with no freeness or finite generation. -/
theorem quotient_laurentSeries_iff_span_image_eq (hf : IsBaseChange S⸨X⸩ f)
    (hp : span R⸨X⸩ (P : Set M) = ⊤)
    {g : (M ⧸ P) →ₗ[R⟦X⟧] (N ⧸ Q)}
    (h : ∀ x, g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x)) :
    IsBaseChange S (g.restrictScalars R) ↔ span S⟦X⟧ (f '' P) = Q := by
  have ht : Module.IsTorsion' (M ⧸ P) (Submonoid.powers (PowerSeries.X : R⟦X⟧)) := by
    rw [isTorsion'_quotient_iff]
    exact (span_eq_top_iff_forall_exists_smul_mem (Submonoid.powers _) (F := R⸨X⸩)).mp hp
  rw [restrictScalars_iff_of_isTorsion'_X g ht]
  exact ((restrictScalars_powerSeries_iff f).mpr hf).quotient_iff_span_image_eq h

end IsBaseChange
