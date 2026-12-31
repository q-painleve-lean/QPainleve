/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.LinearAlgebra.Prod.Pi

/-! # Presentations of finitely generated systems of forms

Finitely many generators of a relation module give a presentation
with finite free target.
-/

public section

open Module Submodule

namespace LinearMap

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The dual image of a finite system of forms is their span. -/
theorem range_dualMap_pi_eq_span {ι : Type*} [Finite ι] (g : ι → Dual R M) :
    range (pi g).dualMap = span R (Set.range g) := by
  let f : M →ₗ[R] R := 0
  have he := range_dualMap_prod_pi f g
  simp only [f, span_singleton_eq_bot.mpr rfl, bot_sup_eq, range_dualMap_dual_eq_span_singleton,
    ← span_range_eq_iSup] at he
  rw [← he]
  apply le_antisymm
  · simpa only [dualMap_comp_dualMap] using!
      range_comp_le_range (snd R R (ι → R)).dualMap (f.prod (pi g)).dualMap
  · rw [show (0 : M →ₗ[R] R).prod (pi g) = (inr R R (ι → R)).comp (pi g) from rfl,
      ← dualMap_comp_dualMap]
    exact
      range_comp_le_range (inr R R (ι → R)).dualMap (pi g).dualMap

end LinearMap

namespace Submodule

open LinearMap

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {B : Submodule R (Dual R M)}

/-- Every finitely generated system of forms is the dual image of
a map into a finite free module. -/
theorem FG.exists_range_dualMap_eq (h : B.FG) :
    ∃ (n : ℕ) (d : M →ₗ[R] Fin n → R), range d.dualMap = B := by
  obtain ⟨n, g, rfl⟩ := fg_iff_exists_fin_generating_family.mp h
  exact ⟨n, LinearMap.pi g, range_dualMap_pi_eq_span g⟩

end Submodule
