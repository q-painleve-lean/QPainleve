/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.ScalarExtension
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Coefficient
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Separation by one Laurent expansion after arbitrary base change

For a projective Laurent polynomial module, coefficient functionals
separate tensors. After extending the functionals to one completed
end, each coefficient is a finite sum of tests on the factors. Each
test vanishes on a sufficiently deep lattice.
-/

public section

open scoped LaurentSeries PowerSeries LaurentPolynomial Pointwise TensorProduct
open TauCeti.LaurentSeries Submodule LinearMap

namespace IsBaseChange

variable {R W ι : Type*} [CommSemiring R] [AddCommMonoid W] [Module R[T;T⁻¹] W]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, Module R[T;T⁻¹] (M i)] [∀ i, IsScalarTower R[T;T⁻¹] R⸨X⸩ (M i)]
    {f : W →ₗ[R[T;T⁻¹]] ∀ i, M i} (hf : IsBaseChange R⸨X⸩ f)

variable [Module R W] [IsScalarTower R R[T;T⁻¹] W] [Finite ι] [Module.Projective R[T;T⁻¹] W]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    {L : ∀ i, Submodule R⟦X⟧ (M i)} (hL : ∀ i, (L i).FG)

variable {J : ι → Type*} (P : ∀ i, J i → Submodule R W)
    (hp : ∀ i (n : ℤ), ∃ j, ∀ w ∈ P i j, f w i ∈ (unitX : R⸨X⸩ˣ) ^ n • L i)

include hf hL hp

/-- After tensoring with any coefficient module, the images of the
cuts have zero common intersection. The cuts need only reach arbitrary
precision separately in each factor. -/
theorem iInf_iInf_range_lTensor_eq_bot_of_laurentSeries
    (V : Type*) [AddCommMonoid V] [Module R V] :
    ⨅ i, ⨅ j, range (lTensor V (P i j).subtype) = ⊥ := by
  classical
  let := Fintype.ofFinite ι
  apply eq_bot_iff.mpr
  intro x hx
  rw [mem_bot]
  apply hf.eq_zero_of_forall_lTensor_laurentSeries_coeff_eq_zero
  intro l k
  obtain ⟨a, ha⟩ := (lsum R⸨X⸩ M R⸨X⸩).surjective l
  let b (i : ι) := ((a i).restrictScalars R[T;T⁻¹]).comp ((proj i).comp f)
  let c (i : ι) : W →ₗ[R] R := (HahnSeries.coeff.linearMap k).comp ((b i).restrictScalars R)
  have he : HahnSeries.coeff.linearMap k ∘ₗ
      (l.restrictScalars R[T;T⁻¹] ∘ₗ f).restrictScalars R = ∑ i, c i := by
    ext w
    change (l (f w)).coeff k = _
    rw [← ha, lsum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    exact map_sum (HahnSeries.coeff.linearMap (R := R) k) _ _
  rw [he, lTensor_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨m, hm⟩ := (hL i).exists_forall_coeff_eq_zero_on_zpow_smul (a i)
  obtain ⟨j, hj⟩ := hp i (k - m + 1)
  obtain ⟨y, rfl⟩ := (mem_iInf _).mp ((mem_iInf _).mp hx i) j
  have hc : c i ∘ₗ (P i j).subtype = 0 := by
    ext w
    exact hm _ k (by omega) _ (hj w w.property)
  rw [← lTensor_comp_apply, hc, lTensor_zero, LinearMap.zero_apply]

/-- Joint separation of the Laurent cuts survives every coefficient
algebra, including non-flat scalar extensions. -/
theorem iInf_iInf_baseChange_eq_bot_of_laurentSeries
    (S : Type*) [Semiring S] [Algebra R S] :
    ⨅ i, ⨅ j, (P i j).baseChange S = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [mem_bot, ← Submodule.mem_bot R,
    ← hf.iInf_iInf_range_lTensor_eq_bot_of_laurentSeries hL P hp S]
  simp only [mem_iInf] at hx ⊢
  exact hx

end IsBaseChange
