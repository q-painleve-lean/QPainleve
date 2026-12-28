/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Weight.Coefficient.Basic
public import QPainleve.ToricQConnection.Filtration.Weight.Interval
public import QPainleve.Algebra.Module.Filtration.Geometric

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
    (s : ℤ) (h₀ : P i s ≤ (P i (s + k)).comap T)
    (h₁ : P i (s + 1) ≤ (P i (s + k + 1)).comap T) :
    H.coefficient i hp hq (s + k) ∘ₗ T =
      Subquotient.map T h₀ h₁ ∘ₗ H.coefficient i hp hq s := by
  rw [coefficient_def, coefficient_def]
  apply filtrationCoeff_intertwine _ _ _ _ _ _ _ _ T h₀ h₁ (q ^ k) _ (ht _)
  rw [add_comm, zpow_add, Units.val_mul]

/-- On a separated filtration, coefficientwise action with a fixed shift
is equivalent to a filtration bound and the boundary commutation law.
The maps on graded pieces are forced. -/
theorem coefficient_shift_iff (hsep : ⨅ n, P i n = ⊥) (T : Module.End R M) (k : ℤ) :
    (∀ s : ℤ, ∃! g : (P i s).Subquotient (P i (s + 1)) →ₗ[R]
        (P i (s + k)).Subquotient (P i (s + k + 1)),
      H.coefficient i hp hq (s + k) ∘ₗ T = g ∘ₗ H.coefficient i hp hq s) ↔
      (∀ n, P i n ≤ (P i (n + k)).comap T) ∧
        ∀ b : L (β i), ∀ x, a (β i) b (T x) = (↑(q ^ k) : R) • T (a (β i) b x) := by
  simp only [coefficient_def]
  rw [filtrationCoeff_shift_iff (H.antitone i) (H.exhaustive i)
    (H.normalized_scalar i hp) hq hsep]
  refine and_congr_right fun _ ↦ ⟨fun ht b x ↦ ?_, fun ht ↦ ht _⟩
  let ev := LinearEquiv.ofBijective (p i) hp
  have he : b = ev b • ev.symm 1 := by simp [← map_smul]
  rw [he, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ht, smul_comm]

/-- The action intertwines all coefficients with the tensor action on
grades. The equality is between maps on the full tensor product. -/
theorem coefficient_comp_lift (l : Λ) (s : ℤ)
    (hi : Function.Injective (lift (a l) ∘ₗ (P i s).subtype.lTensor (L l)))
    (ht : ∀ b : L l, ∀ c : L (β i), ∀ x, a (β i) c (a l b x) =
      (↑(q ^ wgt l i) : R) • a l b (a (β i) c x)) :
    H.coefficient i hp hq (s + wgt l i) ∘ₗ lift (a l) =
      (H.intervalEquiv l i s hi zero_le_one).toLinearMap ∘ₗ
        (H.coefficient i hp hq s).lTensor (L l) := by
  apply TensorProduct.ext'
  intro b x
  rw [LinearMap.comp_apply, lift.tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, intervalEquiv_tmul]
  exact DFunLike.congr_fun
    (H.coefficient_shift i hp hq (a l b) _ (ht b) s (H.le_comap_action b i s)
      (by rw [add_right_comm s (wgt l i) 1]; exact H.le_comap_action b i _)) x

/-- Conversely, on a separated filtration the tensor identities force
the boundary commutation law for every section. -/
theorem commutation_of_coefficient_comp_lift (hsep : ⨅ n, P i n = ⊥)
    (l : Λ) (hi : ∀ s, Function.Injective (lift (a l) ∘ₗ (P i s).subtype.lTensor (L l)))
    (ht : ∀ s : ℤ, H.coefficient i hp hq (s + wgt l i) ∘ₗ lift (a l) =
      (H.intervalEquiv l i s (hi s) zero_le_one).toLinearMap ∘ₗ
        (H.coefficient i hp hq s).lTensor (L l)) (b : L l) (c : L (β i)) (x : M) :
    a (β i) c (a l b x) = (↑(q ^ wgt l i) : R) • a l b (a (β i) c x) := by
  refine ((H.coefficient_shift_iff i hp hq hsep (a l b) (wgt l i)).mp ?_).2 c x
  intro s
  let g := (H.intervalEquiv l i s (hi s) zero_le_one).toLinearMap ∘ₗ TensorProduct.mk R _ _ b
  have he : H.coefficient i hp hq (s + wgt l i) ∘ₗ a l b = g ∘ₗ H.coefficient i hp hq s := by
    ext y
    simpa [g] using DFunLike.congr_fun (ht s) (b ⊗ₜ[R] y)
  exact ⟨g, he, fun _ hg ↦ (LinearMap.cancel_right (H.coefficient_surjective i hp hq s)).mp
    (hg.symm.trans he)⟩

end QPainleve.ToricQConnection.HasWeightFiltration
