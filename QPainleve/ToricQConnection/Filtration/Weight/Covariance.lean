/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Weight.Coefficient
public import QPainleve.ToricQConnection.Filtration.Weight.Interval
import QPainleve.Algebra.Module.Filtration.Geometric

/-!
# Detecting homogeneous operators by coefficients

Compatibility with all coefficients detects both the filtration degree
and the commutation relation with boundary sections. For the weight
action the maps on grades come from the full tensor equivalences.
-/

public section

open Submodule Module.End TensorProduct

namespace QPainleve.ToricQConnection.HasWeightFiltration

universe w

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι Λ : Type*} [Fintype ι] {L : Λ → Type*}
    [∀ l, AddCommMonoid (L l)] [∀ l, Module R (L l)]
    {a : ∀ l, L l →ₗ[R] Module.End R M} {wgt : Λ → ι → ℤ}
    {β : ι → Λ} {p : ∀ i, L (β i) →ₗ[R] R}
    {d : ι → ℤ} {q : Rˣ} {P : ι → ℤ → Submodule R M}
    (H : HasWeightFiltration.{w} a wgt β p d q P)
    (i : ι) (hp : Function.Bijective (p i)) (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

/-- Covariance for any filtered operator of degree k with the prescribed
commutation factor at the boundary. -/
theorem coefficient_shift (T : Module.End R M) (k : ℤ)
    (ht : ∀ b : L (β i), ∀ x, a (β i) b (T x) = (↑(q ^ k) : R) • T (a (β i) b x))
    (hf : ∀ n, P i n ≤ (P i (n + k)).comap T) (s : ℤ) :
    H.coefficient i hp hq (s + k) ∘ₗ T =
      Subquotient.map T (hf s) (show P i (s + 1) ≤ (P i (s + k + 1)).comap T by
        rw [add_right_comm s k 1]
        exact hf _) ∘ₗ H.coefficient i hp hq s := by
  rw [coefficient_def, coefficient_def]
  exact filtrationCoeff_shift (H.antitone i) (H.exhaustive i)
    (H.normalized_scalar i hp) hq T k (ht _) hf s

/-- On a separated filtration, coefficientwise action with a fixed shift
is equivalent to a filtration bound and the boundary commutation law.
The maps on graded pieces are forced. -/
theorem coefficient_shift_iff (hsep : ⨅ n, P i n = ⊥) (T : Module.End R M) (k : ℤ) :
    (∀ s : ℤ, ∃! g : (P i s).Subquotient (P i (s + 1)) →ₗ[R]
        (P i (s + k)).Subquotient (P i (s + k + 1)),
      H.coefficient i hp hq (s + k) ∘ₗ T = g ∘ₗ H.coefficient i hp hq s) ↔
      (∀ n, P i n ≤ (P i (n + k)).comap T) ∧
        ∀ b : L (β i), ∀ x, a (β i) b (T x) = (↑(q ^ k) : R) • T (a (β i) b x) := by
  constructor
  · intro h
    constructor
    · intro n x hx
      rw [mem_comap, H.mem_iff_coefficient_eq_zero i hp hq]
      intro t ht
      obtain ⟨s, rfl⟩ : ∃ s, s + k = t := ⟨t - k, sub_add_cancel ..⟩
      obtain ⟨g, hg, _⟩ := h s
      rw [← LinearMap.comp_apply, hg, LinearMap.comp_apply,
        (H.mem_iff_coefficient_eq_zero i hp hq n x).mp hx s (by omega), map_zero]
    · intro b x
      apply H.ext_of_coefficient i hp hq hsep
      intro t
      obtain ⟨s, rfl⟩ : ∃ s, s + k = t := ⟨t - k, sub_add_cancel ..⟩
      obtain ⟨g, hg, _⟩ := h s
      have he (z : M) : H.coefficient i hp hq (s + k) (T z) =
          g (H.coefficient i hp hq s z) := DFunLike.congr_fun hg z
      rw [coefficient_apply_boundary, he, map_smul, he, coefficient_apply_boundary,
        map_smul, zpow_add, Units.val_mul, ← mul_smul, ← mul_assoc, mul_comm _ (↑(q ^ k) : R)]
  · rintro ⟨hf, ht⟩ s
    refine ⟨_, H.coefficient_shift i hp hq T k ht hf s, fun g hg ↦ ?_⟩
    exact LinearMap.cancel_right (H.coefficient_surjective i hp hq s) |>.mp
      (hg.symm.trans (H.coefficient_shift i hp hq T k ht hf s))

/-- The action intertwines all coefficients with the tensor action on
grades. The equality is between maps on the full tensor product. -/
theorem coefficient_comp_lift (l : Λ) (hi : Function.Injective (lift (a l)))
    (ht : ∀ b : L l, ∀ c : L (β i), ∀ x, a (β i) c (a l b x) =
      (↑(q ^ wgt l i) : R) • a l b (a (β i) c x)) (s : ℤ) :
    H.coefficient i hp hq (s + wgt l i) ∘ₗ lift (a l) =
      (H.intervalEquiv l hi i s zero_le_one).toLinearMap ∘ₗ
        (H.coefficient i hp hq s).lTensor (L l) := by
  apply TensorProduct.ext'
  intro b x
  rw [LinearMap.comp_apply, lift.tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, intervalEquiv_tmul]
  exact DFunLike.congr_fun
    (H.coefficient_shift i hp hq (a l b) _ (ht b) (H.le_comap_action b i) s) x

/-- Conversely, on a separated filtration the tensor identities force
the boundary commutation law for every section. -/
theorem commutation_of_coefficient_comp_lift (hsep : ⨅ n, P i n = ⊥)
    (l : Λ) (hi : Function.Injective (lift (a l)))
    (ht : ∀ s : ℤ, H.coefficient i hp hq (s + wgt l i) ∘ₗ lift (a l) =
      (H.intervalEquiv l hi i s zero_le_one).toLinearMap ∘ₗ
        (H.coefficient i hp hq s).lTensor (L l)) (b : L l) (c : L (β i)) (x : M) :
    a (β i) c (a l b x) = (↑(q ^ wgt l i) : R) • a l b (a (β i) c x) := by
  refine ((H.coefficient_shift_iff i hp hq hsep (a l b) (wgt l i)).mp ?_).2 c x
  intro s
  let g := (H.intervalEquiv l hi i s zero_le_one).toLinearMap ∘ₗ TensorProduct.mk R _ _ b
  have he : H.coefficient i hp hq (s + wgt l i) ∘ₗ a l b = g ∘ₗ H.coefficient i hp hq s := by
    ext y
    simpa [g] using DFunLike.congr_fun (ht s) (b ⊗ₜ[R] y)
  exact ⟨g, he, fun _ hg ↦ (LinearMap.cancel_right (H.coefficient_surjective i hp hq s)).mp
    (hg.symm.trans he)⟩

end QPainleve.ToricQConnection.HasWeightFiltration
