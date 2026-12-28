/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Exchange.Flag
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Collision.Subquotient

/-! # The cut between consecutive equal labels of the same rank -/

public section

open Module Grassmannian Submodule.Subquotient
open scoped Module.Grassmannian

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {a b : R} {r s : ℕ} {U L V : Submodule R M}

namespace IsScalarFlag

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) {i j : Fin n} (hij : i.succ = j.castSucc)
    (hv : F j.succ ≤ (F j.succ).comap T) (hu : F i.castSucc ≤ (F i.castSucc).comap T)
    (hc : c i = c j) (hd : d i = d j)

include H hij hc hd

/-- Two equal labels of equal rank admit exchange precisely when
the shifted operator gives a bijection from the upper factor onto
the lower. The map is on the two original successive quotients. -/
theorem canExchange_iff_bijective :
    CanExchange (Subquotient.map T hv hu) (c i) (c j) (d i) (d j) ↔
      Function.Bijective (Subquotient.map (T - c i • 1)
        (show F j.succ ≤ (F i.succ).comap _ by rw [hij, hc]; exact fun _ hx ↦ H.scalar j _ hx)
        (show F i.succ ≤ (F i.castSucc).comap _ by exact fun _ hx ↦ H.scalar i _ hx)) := by
  have := H.finite i
  have := H.projective i
  have : Module.Finite R ((F j.succ).Subquotient (F i.succ)) := by
    rw [hij]
    exact H.finite j
  have : Projective R ((F j.succ).Subquotient (F i.succ)) := by
    rw [hij]
    exact H.projective j
  have h₁ : F j.succ ≤ (F i.succ).comap (T - c i • 1) := by
    rw [hc, hij]
    exact fun _ hx ↦ H.scalar j _ hx
  have h₂ : F i.succ ≤ (F i.castSucc).comap (T - c i • 1) := fun _ hx ↦ H.scalar i _ hx
  rw [← hc, ← hd]
  exact Subquotient.canExchange_iff_bijective
    (H.monotone (hij.le.trans j.castSucc_le_succ)) (H.monotone i.castSucc_le_succ)
    hv hu h₁ h₂ (H.rank i) (by rw [hij, hd]; exact H.rank j)

/-- An admissible crossing at a repeated label of the same rank
leaves the actual filtration unchanged. -/
theorem exchangeStep_eq
    (h : CanExchange (Subquotient.map T hv hu) (c i) (c j) (d i) (d j)) :
    exchangeStep T (c i) (c j) (d i) (d j) (F i.castSucc) (F j.succ) = F i.succ := by
  have h' := H.exchangeStep_reverse hij hv hu h
  rw [hc, hd] at h' ⊢
  exact h'

end IsScalarFlag

end Submodule
