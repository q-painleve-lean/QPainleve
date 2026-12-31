/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.Prod.Pi

/-! # Presentations of finitely generated systems of forms

The dual image of a map into a projective module determines its kernel
after any extension of scalars. Conversely, finitely many generators of
a relation module give a presentation with finite free target.
-/

public section

open Module Submodule
open scoped TensorProduct

namespace LinearMap

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Over every algebra the forms in the dual image of a map into a
projective module detect its kernel. -/
theorem mem_ker_baseChange_iff_forall_mem_range_dualMap [Projective R N]
    (d : M →ₗ[R] N) (x : S ⊗[R] M) :
    x ∈ ker (d.baseChange S) ↔
      ∀ φ ∈ range d.dualMap, Module.Dual.baseChange S φ x = 0 := by
  simpa only [iSup_const, Ideal.mem_bot, bot_smul, mem_bot, forall_const, mem_ker] using
    (forall_mem_iSup_range_dualMap_baseChange_iff (fun _ : Unit ↦ d) ⊥ x).symm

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
