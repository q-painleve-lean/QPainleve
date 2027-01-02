/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.Rescale.Completion
public import TauCeti.RingTheory.LaurentSeries.Rescale
import QPainleve.Algebra.Module.LinearMap.Factor
import QPainleve.LinearAlgebra.TensorProduct.Semilinear
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-!
# Rescaling after inverting the formal parameter

Extension to the punctured disc is by semilinear base change.
Surjectivity on completions carries the image of the completed module onto the
corresponding image in the target.
-/

public noncomputable section

open scoped TensorProduct LaurentSeries PowerSeries
open Polynomial AdicCompletion TauCeti.LaurentSeries

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion

namespace Polynomial

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]
    [AddCommGroup N] [Module R[X] N] (q : Rˣ)
    (f : M →ₛₗ[(aeval (R := R) (C (q : R) * X)).toRingHom] N)

local notation "I" => Ideal.span (singleton (X : R[X]) : Set R[X])
local notation "σ" => (AlgEquiv.toRingEquiv (rescale q) : R⸨X⸩ →+* R⸨X⸩)
local notation "A(" U ")" => AdicCompletion I U
local notation "V(" U ")" => R⸨X⸩ ⊗[R⟦X⟧] A(U)
local notation "ι(" U ")" => TensorProduct.mk R⟦X⟧ R⸨X⸩ A(U) 1

/-- Invert the parameter in the rescaling map of completed modules. -/
def rescaleLaurentCompletion : V(M) →ₛₗ[σ] V(N) :=
  f.rescaleCompletion.baseChangeₛₗ (τ := σ) (rescale_coe q)

@[simp↓] theorem rescaleLaurentCompletion_tmul (a : R⸨X⸩) (x : A(M)) :
    rescaleLaurentCompletion q f (a ⊗ₜ[R⟦X⟧] x) =
      rescale q a ⊗ₜ[R⟦X⟧] f.rescaleCompletion x :=
  LinearMap.baseChangeₛₗ_tmul (τ := σ) _ (rescale_coe q) a x

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- A bijective shift of polynomial models induces a bijection on their
punctured completions. -/
theorem bijective_rescaleLaurentCompletion (hf : Function.Bijective f) :
    Function.Bijective (rescaleLaurentCompletion q f) := by
  have := PowerSeries.ringHomInvPair_rescale (Units.mul_inv q)
  unfold rescaleLaurentCompletion
  exact LinearMap.bijective_baseChangeₛₗ _ _ (f.bijective_rescaleCompletion q.isUnit hf)

/-- Surjectivity on completed models suffices to carry the integral
image onto the target integral image after inverting the parameter. -/
theorem image_range_rescaleLaurentCompletion (hf : Function.Surjective f.rescaleCompletion) :
    rescaleLaurentCompletion q f '' Set.range ι(M) = Set.range ι(N) := by
  rw [← Set.range_comp]
  have he : rescaleLaurentCompletion q f ∘ ι(M) = ι(N) ∘ f.rescaleCompletion := by
    ext x
    simp only [Function.comp_apply, TensorProduct.mk_apply, rescaleLaurentCompletion_tmul, map_one]
  rw [he, hf.range_comp]

/-- The extension is uniquely determined by the original vectors
among maps taking the completed model into the target model. Only
the target needs to embed into its punctured completion. -/
theorem eq_rescaleLaurentCompletion_iff (hi : Function.Injective ι(N))
    (g : V(M) →ₛₗ[σ] V(N)) :
    g = rescaleLaurentCompletion q f ↔
      (∀ x, g (ι(M) x) ∈ LinearMap.range ι(N)) ∧
        ∀ x, g (ι(M) (of I M x)) = ι(N) (of I N (f x)) := by
  constructor
  · rintro rfl
    constructor
    · intro x
      exact ⟨f.rescaleCompletion x, by
        rw [TensorProduct.mk_apply, TensorProduct.mk_apply, rescaleLaurentCompletion_tmul,
          map_one]⟩
    · intro x
      rw [TensorProduct.mk_apply, TensorProduct.mk_apply, rescaleLaurentCompletion_tmul,
        map_one, LinearMap.rescaleCompletion_of]
  rintro ⟨h, he⟩
  let G := g.restrictScalarsₛₗ (τ := PowerSeries.rescale (q : R)) (rescale_coe q)
  have hG : ⇑G = g := LinearMap.coe_restrictScalarsₛₗ _ _
  obtain ⟨H, e, -⟩ := (LinearMap.existsUnique_comp_eq_iff_range_subset
    (PowerSeries.rescale (q : R)) (G.comp ι(M)) ι(N) hi).mpr (by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.comp_apply, hG]
      exact h x)
  have he' (x : A(M)) : ι(N) (H x) = g (ι(M) x) := by
    simpa only [LinearMap.comp_apply, hG] using LinearMap.congr_fun e x
  have hc : H = f.rescaleCompletion := by
    apply (f.eq_rescaleCompletion_iff _).mpr
    intro x
    apply hi
    rw [he', he]
  have hb : IsBaseChange R⸨X⸩ ι(M) := TensorProduct.isBaseChange _ _ _
  apply LinearMap.ext_on_range hb.span_range_eq_top
  intro x
  rw [← he', hc, TensorProduct.mk_apply, TensorProduct.mk_apply, rescaleLaurentCompletion_tmul,
    map_one]

end Polynomial
