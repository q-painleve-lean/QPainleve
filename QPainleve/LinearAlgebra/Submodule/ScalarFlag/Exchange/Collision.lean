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
  obtain ⟨f, g⟩ := H.adjacent hij
  have := f.finite
  have := f.projective
  have := g.finite
  have := g.projective
  rw [← hc, ← hd] at g ⊢
  exact Subquotient.canExchange_iff_bijective g.le f.le hv hu
    (fun _ hx ↦ g.scalar _ hx) (fun _ hx ↦ f.scalar _ hx) f.rank g.rank

/-- An admissible crossing at a repeated label of the same rank
leaves the actual filtration unchanged. -/
theorem exchangeStep_eq
    (h : CanExchange (Subquotient.map T hv hu) (c i) (c j) (d i) (d j)) :
    exchangeStep T (c i) (c j) (d i) (d j) (F i.castSucc) (F j.succ) = F i.succ := by
  obtain ⟨f, g⟩ := H.adjacent hij
  rw [← hc, ← hd] at g h ⊢
  exact f.exchangeStep_reverse g hv hu h

end IsScalarFlag

end Submodule
