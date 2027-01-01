/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.Semilinear.Operator
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import QPainleve.RingTheory.LaurentSeries.BaseChange

/-!
# Extending a rescaling operator to new Laurent coefficients

Compatibility of the Laurent algebra structure with power series
already forces the coefficientwise map. The target operator is then
canonical even when the comparison map has a kernel.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries

namespace QPainleve.LaurentSeries

open TauCeti.LaurentSeries

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Algebra R⸨X⸩ S⸨X⸩]

variable [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]

/-- Compatibility of rescaling with Laurent coefficient extension. -/
theorem _root_.Units.rescale_algebraMap (p : Rˣ) (c : R⸨X⸩) :
    rescale (Units.map (algebraMap R S : R →* S) p) (algebraMap R⸨X⸩ S⸨X⸩ c) =
      algebraMap R⸨X⸩ S⸨X⸩ (rescale p c) := by
  rw [isScalarTower_iff_algebraMap_eq_mapRingHom.mp inferInstance, mapRingHom_rescale]
  rfl

end QPainleve.LaurentSeries

namespace IsBaseChange

open TauCeti.LaurentSeries QPainleve.LaurentSeries

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Algebra R⸨X⸩ S⸨X⸩] [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]
    [AddCommMonoid M] [Module R⸨X⸩ M]
    [AddCommMonoid N] [Module S N] [Module S⸨X⸩ N] [IsScalarTower S S⸨X⸩ N]
    [Module R⸨X⸩ N] [IsScalarTower R⸨X⸩ S⸨X⸩ N]
    {f : M →ₗ[R⸨X⸩] N} (hf : IsBaseChange S⸨X⸩ f)
    {p : Rˣ} {E : Type*} [EquivLike E M M] [AddEquivClass E M M] {F : E}
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x)

local notation "q" => Units.map (algebraMap R S : R →* S) p

include hf hF in
/-- The extension is characterized jointly by rescaling in the target
coordinate and compatibility on the original module. -/
theorem existsUnique_rescale_operator :
    ∃! G : N ≃ₗ[S] N, (∀ c : S⸨X⸩, ∀ y, G (c • y) = rescale q c • G y) ∧
      ∀ x, f (F x) = G (f x) := by
  have h : ∀ a, (rescale q).toRingEquiv (algebraMap R⸨X⸩ S⸨X⸩ a) =
      algebraMap R⸨X⸩ S⸨X⸩ ((rescale p).toRingEquiv a) := p.rescale_algebraMap
  have hc : ∀ s, (rescale q).toRingEquiv (algebraMap S S⸨X⸩ s) = algebraMap S S⸨X⸩ s := by
    intro s
    rw [algebraMap_eq_C]
    exact rescale_C q s
  refine ⟨hf.semilinearOperator hc h hF, ⟨hf.semilinearOperator_smul hc h hF,
    fun x ↦ (hf.semilinearOperator_apply hc h hF x).symm⟩, fun G hG ↦ ?_⟩
  exact (hf.eq_semilinearOperator_iff hc h hF hG.1).mpr fun x ↦ (hG.2 x).symm

end IsBaseChange
