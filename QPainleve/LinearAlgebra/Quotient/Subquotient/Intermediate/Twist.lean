/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Intermediate.Basic
public import QPainleve.Algebra.Module.Submodule.Pointwise.Twist

/-! # Invariant submodules under a change of translating automorphism -/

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

end Submodule
