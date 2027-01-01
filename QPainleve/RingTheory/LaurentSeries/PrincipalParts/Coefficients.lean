/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.BaseChange
public import QPainleve.RingTheory.LaurentSeries.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Basic

/-! # Comparing Laurent principal parts across coefficient rings -/

public section

open scoped PowerSeries LaurentSeries
open Submodule

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [Module R N] [Module S N] [Module R⟦X⟧ N] [Module S⟦X⟧ N]
    [IsScalarTower R S N] [IsScalarTower R S⟦X⟧ N] [IsScalarTower R⟦X⟧ S⟦X⟧ N]
    [IsScalarTower S S⟦X⟧ N] {f : M →ₗ[R⟦X⟧] N}
    {P : Submodule R⟦X⟧ M} {Q : Submodule S⟦X⟧ N}

/-- Once the source lattice spans the punctured module, the induced
map of principal parts is a coefficient extension exactly when the
transported lattice generates the target relations over power series.
The target only needs a power series action. -/
theorem IsBaseChange.quotient_laurentSeries_iff_span_image_eq (hf : IsBaseChange S⟦X⟧ f)
    (hp : span R⸨X⸩ (P : Set M) = ⊤)
    {g : (M ⧸ P) →ₗ[R] (N ⧸ Q)}
    (h : ∀ x, g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x)) :
    IsBaseChange S g ↔ span S⟦X⟧ (f '' P) = Q := by
  refine hf.quotient_iff_span_image_eq_of_isTorsion'_X ?_ h
  rw [isTorsion'_quotient_iff]
  exact (span_eq_top_iff_forall_exists_smul_mem (Submonoid.powers _) (F := R⸨X⸩)).mp hp
