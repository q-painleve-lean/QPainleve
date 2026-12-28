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

/-- On a subquotient, changing the translator by a scalar unit and a power of
the stabilizer preserves the translates of each invariant submodule. -/
theorem Subquotient.map_congr_zpow_eq_of_twist {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {B U V : M ≃ₗ[R] M} {q r : R} (hq : IsUnit q)
    (h : ∀ x, B (U x) = q • U (B x)) (hr : IsUnit r) {k : ℤ}
    (he : ∀ x, V x = r • U ((B ^ k) x)) {P Q P' Q' : Submodule R M}
    (hP : P.map B.toLinearMap = P) (hQ : Q.map B.toLinearMap = Q) {l : ℤ}
    (hUp : P.map (U ^ l).toLinearMap = P') (hUq : Q.map (U ^ l).toLinearMap = Q')
    (hVp : P.map (V ^ l).toLinearMap = P') (hVq : Q.map (V ^ l).toLinearMap = Q')
    {L : Submodule R (P.Subquotient Q)} (hL : L.map (congr B hP hQ).toLinearMap = L) :
    L.map (congr (V ^ l) hVp hVq).toLinearMap = L.map (congr (U ^ l) hUp hUq).toLinearMap := by
  have hB := (map_intermediate_eq_iff B hP hQ L L).mpr hL
  apply (map_intermediate_eq_iff (V ^ l) hVp hVq L _).mp
  exact (zpow_smul_eq_of_twist hq h hr he (P := intermediate _ _ L) hB l).trans
    ((map_intermediate_eq_iff (U ^ l) hUp hUq L _).mpr rfl)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ℤ → Submodule R M} {U : M ≃ₗ[R] M}
    (hu : ∀ i, (P i).map U.toLinearMap = P (i + 1))

namespace Subquotient

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {q : Rˣ}
    {A : Fin (n + 1) → Submodule R ((P 0).Subquotient (P 1))}

include hu in
/-- Translate a flag on the degree-zero quotient to any integer degree. -/
theorem isScalarFlag_map_zpow {B : Module.End R M}
    (hb : ∀ i, P i ≤ (P i).comap B) (h : ∀ x, B (U x) = (q : R) • U (B x))
    (H : IsScalarFlag (map B (hb 0) (hb 1)) c d ⊥ ⊤ A) (l : ℤ) :
    IsScalarFlag (map B (hb l) (hb (l + 1))) (fun i ↦ (↑(q ^ l) : R) * c i) d ⊥ ⊤
      (fun j ↦ (A j).map (congr (U ^ l)
        ((map_zpow_eq_add hu l 0).trans (congrArg P (add_zero l)))
        (map_zpow_eq_add hu l 1)).toLinearMap) := by
  have hu₀ := (map_zpow_eq_add hu l 0).trans (congrArg P (add_zero l))
  have hw (x : M) : U (B x) = (↑q⁻¹ : R) • B (U x) := by
    rw [h, smul_smul, Units.inv_mul, one_smul]
  have hl (x : M) : B ((U ^ l) x) = (↑(q ^ l) : R) • (U ^ l) (B x) := by
    rw [LinearEquiv.zpow_apply_eq_smul_of_apply_eq_smul hw, inv_zpow,
      smul_smul, Units.mul_inv, one_smul]
  have hm := H.map (T' := map B (hb l) (hb (l + 1)))
    (congr (U ^ l) hu₀ (map_zpow_eq_add hu l 1)) (u := (↑(q ^ l) : R))
    (by
      intro y
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ y
      rw [congr_mk, map_mk, map_mk, congr_mk, ← Quotient.mk_smul]
      exact congrArg Quotient.mk (Subtype.ext (hl x)))
  rwa [Submodule.map_bot, Submodule.map_top, LinearEquiv.range] at hm

include hu in
/-- A unit times the translating operator composed with an integer power of
the grade-preserving operator yields exactly the same flags in every degree. -/
theorem map_zpow_eq_of_twist {B V : M ≃ₗ[R] M}
    (hb : ∀ i, (P i).map B.toLinearMap = P i) (h : ∀ x, B (U x) = (q : R) • U (B x))
    (H : IsScalarFlag (congr B (hb 0) (hb 1)).toLinearMap c d ⊥ ⊤ A)
    (hc : ∀ i, IsUnit (c i))
    {r : R} (hr : IsUnit r) {k : ℤ} (he : ∀ x, V x = r • U ((B ^ k) x))
    (l : ℤ) (j : Fin (n + 1)) :
    (A j).map (congr (V ^ l)
        ((map_zpow_eq_add_of_twist hu hb hr he l 0).trans (congrArg P (add_zero l)))
        (map_zpow_eq_add_of_twist hu hb hr he l 1)).toLinearMap =
      (A j).map (congr (U ^ l)
        ((map_zpow_eq_add hu l 0).trans (congrArg P (add_zero l)))
        (map_zpow_eq_add hu l 1)).toLinearMap := by
  exact map_congr_zpow_eq_of_twist q.isUnit h hr he (hb 0) (hb 1) _ _ _ _
    (H.map_eq_self (by rw [Submodule.map_bot]) hc j)

end Subquotient

end Submodule
