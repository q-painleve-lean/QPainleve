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

end Module.End
