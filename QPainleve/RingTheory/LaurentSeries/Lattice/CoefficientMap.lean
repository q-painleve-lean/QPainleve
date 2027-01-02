/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-! # Comparison of projective lattices under Laurent coefficient maps -/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct

namespace LinearMap

variable {R S U V : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid U] [Module R⟦X⟧ U] [Module R⸨X⸩ U] [IsScalarTower R⟦X⟧ R⸨X⸩ U]
    [AddCommMonoid V] [Module S⟦X⟧ V] [Module S⸨X⸩ V] [IsScalarTower S⟦X⟧ S⸨X⸩ V]
local notation "τ₀" => HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S)

/-- Restrict a Laurent coefficient map to the corresponding power series rings. -/
def restrictLaurentCoefficients (f : U →ₛₗ[τ₀] V) : U →ₛₗ[algebraMap R⟦X⟧ S⟦X⟧] V :=
  f.restrictScalarsₛₗ (τ := algebraMap R⟦X⟧ S⟦X⟧)
    (by
      intro a
      exact DFunLike.congr_fun (TauCeti.LaurentSeries.mapRingHom_comp_algebraMap
        (algebraMap R S)) a)

@[simp] theorem coe_restrictLaurentCoefficients (f : U →ₛₗ[τ₀] V) :
    ⇑f.restrictLaurentCoefficients = ⇑f := by
  unfold restrictLaurentCoefficients
  exact LinearMap.coe_restrictScalarsₛₗ _ _

/-- View the extension of a power series submodule inside the new
punctured module. The map is defined without requiring injectivity. -/
def liftLaurentCoefficients (f : U →ₛₗ[τ₀] V) (P : Submodule R⟦X⟧ U) :
    S⟦X⟧ ⊗[R⟦X⟧] P →ₗ[S⟦X⟧] V :=
  (f.restrictLaurentCoefficients.comp P.subtype).liftBaseChangeSemilinear (σ := RingHom.id S⟦X⟧)

@[simp] theorem liftLaurentCoefficients_tmul (f : U →ₛₗ[τ₀] V) (P : Submodule R⟦X⟧ U)
    (a : S⟦X⟧) (x : P) :
    f.liftLaurentCoefficients P (a ⊗ₜ[R⟦X⟧] x) = a • f x := by
  simp only [liftLaurentCoefficients, liftBaseChangeSemilinear_tmul, RingHom.id_apply,
    comp_apply, coe_restrictLaurentCoefficients, Submodule.subtype_apply]

end LinearMap

namespace TauCeti.ProjectiveLattice

variable {R S U V : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup U] [Module R⟦X⟧ U] [Module R⸨X⸩ U] [IsScalarTower R⟦X⟧ R⸨X⸩ U]
    [AddCommGroup V] [Module S⟦X⟧ V] [Module S⸨X⸩ V] [IsScalarTower S⟦X⟧ S⸨X⸩ V]

attribute [local instance] HahnSeries.coefficientAlgebra

local instance : IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩ :=
  .of_algebraMap_eq fun a ↦
    (DFunLike.congr_fun (LaurentSeries.mapRingHom_comp_algebraMap (algebraMap R S)) a).symm

local instance : IsLocalization (Algebra.algebraMapSubmonoid S⟦X⟧
    (Submonoid.powers (PowerSeries.X : R⟦X⟧))) S⸨X⸩ := by
  rw [Algebra.algebraMapSubmonoid_powers, PowerSeries.algebraMap_X]
  exact LaurentSeries.of_powerSeries_localization

local notation "T" => Submonoid.powers (PowerSeries.X : R⟦X⟧)

variable (L : ProjectiveLattice R⟦X⟧ R⸨X⸩ U)
    {f : U →ₛₗ[(HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S))] V}
    (hf : letI := Module.compHom V (HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S))
          letI := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ V
          IsBaseChange S⸨X⸩ (f.toLinearMapOfCompHom fun _ _ ↦ rfl))
    {Q : Submodule S⟦X⟧ V}
    (he : Submodule.span S⟦X⟧ (f '' L) = Q)

/-- A projective lattice expanding to a prescribed target span identifies
the tensor product over power series with that span. -/
def coefficientEquiv : S⟦X⟧ ⊗[R⟦X⟧] L.toSubmodule ≃ₗ[S⟦X⟧] Q :=
  letI := Module.compHom V (HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R S))
  letI := Module.compHom V (algebraMap R⟦X⟧ S⸨X⸩)
  letI := IsScalarTower.of_compHom R⸨X⸩ S⸨X⸩ V
  letI := IsScalarTower.of_compHom R⟦X⟧ S⸨X⸩ V
  letI := IsScalarTower.to₁₂₄ R⟦X⟧ R⸨X⸩ S⸨X⸩ V
  letI := IsScalarTower.to₁₂₄ R⟦X⟧ S⟦X⟧ S⸨X⸩ V
  (L.baseChangeEquiv S⟦X⟧ T hf).trans
    (LinearEquiv.ofEq _ _ ((L.toSubmodule_baseChange T hf).trans (by
      rw [LinearMap.coe_toLinearMapOfCompHom]
      exact he)))

@[simp] theorem coe_coefficientEquiv_apply (x : S⟦X⟧ ⊗[R⟦X⟧] L.toSubmodule) :
    (L.coefficientEquiv hf he x : V) = f.liftLaurentCoefficients L.toSubmodule x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.liftLaurentCoefficients_tmul]
    simp only [coefficientEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
      baseChangeEquiv_tmul, LinearMap.coe_toLinearMapOfCompHom]
  | add x y hx hy => rw [map_add, Submodule.coe_add, hx, hy, map_add]

@[simp] theorem liftLaurentCoefficients_coefficientEquiv_symm (x : Q) :
    f.liftLaurentCoefficients L.toSubmodule ((L.coefficientEquiv hf he).symm x) = x := by
  rw [← L.coe_coefficientEquiv_apply hf he, LinearEquiv.apply_symm_apply]

include hf in
/-- After a coefficient extension of the punctured module, the induced
map identifies the tensor product of the original projective lattice
with a given submodule precisely when its image generates that submodule. -/
theorem existsUnique_equiv_liftLaurentCoefficients_iff :
    (∃! e : S⟦X⟧ ⊗[R⟦X⟧] L.toSubmodule ≃ₗ[S⟦X⟧] Q,
      ∀ x, (e x : V) = f.liftLaurentCoefficients L.toSubmodule x) ↔
      Submodule.span S⟦X⟧ (f '' L) = Q := by
  constructor
  · rintro ⟨e, he, -⟩
    let P := Submodule.span S⟦X⟧ (f '' L)
    let d := L.coefficientEquiv hf (Q := P) rfl
    have h : Subtype.val ∘ d = (Subtype.val ∘ e : _ → V) := by
      funext x
      exact (L.coe_coefficientEquiv_apply hf rfl x).trans (he x).symm
    apply SetLike.coe_injective
    have h' := congrArg Set.range h
    rwa [d.surjective.range_comp, e.surjective.range_comp,
      Subtype.range_coe, Subtype.range_coe] at h'
  · intro h
    refine ⟨L.coefficientEquiv hf h, L.coe_coefficientEquiv_apply hf h, fun e he ↦ ?_⟩
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext ((he x).trans (L.coe_coefficientEquiv_apply hf h x).symm)

end TauCeti.ProjectiveLattice
