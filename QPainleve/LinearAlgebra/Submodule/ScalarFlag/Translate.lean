/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intermediate
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport
public import QPainleve.Algebra.Module.Submodule.Pointwise.Twist
import QPainleve.LinearAlgebra.End.TwistedCommute

/-!
# Translating scalar flags along a filtration

If B U = q U B and U shifts degrees by one, the translated flag at
degree l has scalars q^l cᵢ. A change of U by a unit and a power of B
does not change any of the translated stages.
-/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ℤ → Submodule R M} {U : M ≃ₗ[R] M}
    (hu : ∀ i, (P i).map U.toLinearMap = P (i + 1))

namespace Subquotient

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {q : Rˣ}
    {A : Fin (n + 1) → Submodule R ((P 0).Subquotient (P 1))}

include hu in
/-- Translate a flag on the degree-zero quotient to any integer degree. -/
theorem isScalarFlag_map_zpow {B : Module.End R M} (hP : Antitone P)
    (hb : ∀ i, P i ≤ (P i).comap B) (h : ∀ x, B (U x) = (q : R) • U (B x))
    (H : IsScalarFlag (map B (hb 0) (hb 1)) c d ⊥ ⊤ A) (l : ℤ) :
    IsScalarFlag (map B (hb (l + 0)) (hb (l + 1))) (fun i ↦ (↑(q ^ l) : R) * c i) d ⊥ ⊤
      (fun j ↦ (A j).map (congr (U ^ l) (map_zpow_eq_add hu l 0)
        (map_zpow_eq_add hu l 1)).toLinearMap) := by
  have hw (x : M) : U (B x) = (↑q⁻¹ : R) • B (U x) := by
    rw [h, smul_smul, Units.inv_mul, one_smul]
  have hl (x : M) : B ((U ^ l) x) = (↑(q ^ l) : R) • (U ^ l) (B x) := by
    rw [LinearEquiv.zpow_apply_eq_smul_of_apply_eq_smul hw, inv_zpow,
      smul_smul, Units.mul_inv, one_smul]
  have H' := ((isScalarFlag_intermediate_iff (hP (show (0 : ℤ) ≤ 1 by decide))
    B (hb 0) (hb 1) c d A).mpr H).map (U ^ l) hl
  rw [map_zpow_eq_add hu, map_zpow_eq_add hu] at H'
  apply (isScalarFlag_intermediate_iff (hP (by omega)) B _ _ _ _ _).mp
  have he (j : Fin (n + 1)) := (map_intermediate_eq_iff (U ^ l)
    (map_zpow_eq_add hu l 0) (map_zpow_eq_add hu l 1) (A j) _).mpr rfl
  simp only [← he]
  exact H'

include hu in
/-- A unit times the translating operator composed with an integer power of
the grade-preserving operator yields exactly the same flags in every degree. -/
theorem map_zpow_eq_of_twist {B V : M ≃ₗ[R] M} (hP : Antitone P)
    (hb : ∀ i, (P i).map B.toLinearMap = P i) (h : ∀ x, B (U x) = (q : R) • U (B x))
    (H : IsScalarFlag (congr B (hb 0) (hb 1)).toLinearMap c d ⊥ ⊤ A)
    (hc : ∀ i, IsUnit (c i))
    {r : R} (hr : IsUnit r) {k : ℤ} (he : ∀ x, V x = r • U ((B ^ k) x))
    (l : ℤ) (j : Fin (n + 1)) :
    (A j).map (congr (V ^ l)
        (map_zpow_eq_add_of_twist hu hb q.isUnit h hr he l 0)
        (map_zpow_eq_add_of_twist hu hb q.isUnit h hr he l 1)).toLinearMap =
      (A j).map (congr (U ^ l) (map_zpow_eq_add hu l 0) (map_zpow_eq_add hu l 1)).toLinearMap := by
  rw [coe_congr] at H
  have H' := (isScalarFlag_intermediate_iff (hP (show (0 : ℤ) ≤ 1 by decide))
    B.toLinearMap _ _ c d A).mpr H
  have hv := map_zpow_eq_add_of_twist hu hb q.isUnit h hr he l
  apply (map_intermediate_eq_iff (V ^ l) (hv 0) (hv 1) (A j) _).mp
  exact (zpow_smul_eq_of_twist q.isUnit h hr he (P := intermediate _ _ (A j))
    (H'.map_eq_self (hb 1) hc j) l).trans ((map_intermediate_eq_iff (U ^ l)
      (map_zpow_eq_add hu l 0) (map_zpow_eq_add hu l 1) (A j) _).mpr rfl)

end Subquotient

end Submodule
