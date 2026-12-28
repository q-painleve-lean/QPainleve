/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Ring.Units
public import QPainleve.Algebra.Module.Filtration.Coefficient.Basic

/-!
# Graded eigenvalues in a geometric progression

For the filtration at a toric center, `C` acts by `q^i` on degree `i`. A homogeneous
operator of weight `k` shifts this coefficient to degree `i+k`.
-/

public section

variable {R : Type*}

namespace Module.End

variable [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {F : ℤ → Submodule R M} {C : Module.End R M} {q : Rˣ}
  (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
  (hc : ∀ i : ℤ, ∀ x ∈ F i, C x - (↑(q ^ i) : R) • x ∈ F (i + 1))
  (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

local notation "sep" => Units.isUnit_zpow_sub_zpow_of_lt hq

/-- A homogeneous map commuting with the center up to `q^k` acts on the coefficients
by the induced maps of graded pieces, shifting every degree by `k`. -/
theorem filtrationCoeff_shift (T : Module.End R M) (k : ℤ)
    (ht : ∀ x, C (T x) = (↑(q ^ k) : R) • T (C x))
    (hf : ∀ i, F i ≤ (F (i + k)).comap T) (m : ℤ) :
    filtrationCoeff hF hex (fun i _ ↦ hc i) (sep (m + k)) ∘ₗ T =
      Submodule.Subquotient.map T (hf m)
        (show F (m + 1) ≤ (F (m + k + 1)).comap T by
          rw [add_right_comm m k 1]
          exact hf _) ∘ₗ filtrationCoeff hF hex (fun i _ ↦ hc i) (sep m) := by
  apply filtrationCoeff_intertwine hF hex (fun i _ ↦ hc i) (sep m)
    hF hex (fun i _ ↦ hc i) (sep (m + k))
    T _ _ (q ^ k) _ ht
  rw [add_comm, zpow_add, Units.val_mul]

/-- On a separated filtration, coefficient covariance detects the filtration
shift and the commutation law with the geometric operator. -/
theorem filtrationCoeff_shift_iff (hsep : ⨅ n, F n = ⊥) (T : Module.End R M) (k : ℤ) :
    (∀ s : ℤ, ∃! g : (F s).Subquotient (F (s + 1)) →ₗ[R]
        (F (s + k)).Subquotient (F (s + k + 1)),
      filtrationCoeff hF hex (fun n _ ↦ hc n) (sep (s + k)) ∘ₗ T =
        g ∘ₗ filtrationCoeff hF hex (fun n _ ↦ hc n) (sep s)) ↔
      (∀ n, F n ≤ (F (n + k)).comap T) ∧
        ∀ x, C (T x) = (↑(q ^ k) : R) • T (C x) := by
  let coeff := fun s ↦ filtrationCoeff hF hex (fun n _ ↦ hc n) (sep s)
  constructor
  · intro h
    constructor
    · intro n x hx
      rw [Submodule.mem_comap, mem_iff_filtrationCoeff_eq_zero hF hex
        (fun n _ ↦ hc n) (fun n _ ↦ sep n)]
      intro t ht
      obtain ⟨s, rfl⟩ : ∃ s, s + k = t := ⟨t - k, sub_add_cancel ..⟩
      obtain ⟨g, hg, _⟩ := h s
      rw [← LinearMap.comp_apply, hg, LinearMap.comp_apply,
        (mem_iff_filtrationCoeff_eq_zero hF hex (s := n)
          (fun n _ ↦ hc n) (fun n _ ↦ sep n) x).mp hx s (by omega), map_zero]
    · intro x
      apply ext_of_filtrationCoeff hF hex hc sep hsep
      intro t
      obtain ⟨s, rfl⟩ : ∃ s, s + k = t := ⟨t - k, sub_add_cancel ..⟩
      obtain ⟨g, hg, _⟩ := h s
      have he (z : M) : coeff (s + k) (T z) =
          g (coeff s z) := DFunLike.congr_fun hg z
      rw [filtrationCoeff_apply_end, he, map_smul, he, filtrationCoeff_apply_end,
        map_smul, zpow_add, Units.val_mul, ← mul_smul, mul_comm]
  · rintro ⟨hf, ht⟩ s
    refine ⟨_, filtrationCoeff_shift hF hex hc hq T k ht hf s, fun g hg ↦ ?_⟩
    exact LinearMap.cancel_right (surjective_filtrationCoeff hF hex (fun n _ ↦ hc n) (sep s)) |>.mp
      (hg.symm.trans (filtrationCoeff_shift hF hex hc hq T k ht hf s))

end Module.End
