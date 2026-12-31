/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Pi

/-! # Index of a simultaneous linear system in two blocks -/

public section

namespace LinearMap

variable {ι R W : Type*} {T : ι → Type*} [Ring R]
    [AddCommGroup W] [Module R W] [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]

/-- Grouping the equations in two blocks preserves finiteness of both
defects and the index. No finiteness of the indexing set is required. -/
theorem finite_iff_and_index_pi_of_partition (p : ι → Prop) (a : ∀ i, W →ₗ[R] T i) :
    let b := (LinearMap.pi fun i : Subtype p ↦ a i).prod
      (LinearMap.pi fun i : {i // ¬p i} ↦ a i)
    (Module.Finite R (ker (LinearMap.pi a)) ∧
        Module.Finite R ((∀ i, T i) ⧸ range (LinearMap.pi a)) ↔
      Module.Finite R (ker b) ∧ Module.Finite R
        (((∀ i : Subtype p, T i) × (∀ i : {i // ¬p i}, T i)) ⧸ range b)) ∧
      (LinearMap.pi a).index = b.index := by
  classical
  intro b
  let e := LinearEquiv.piEquivPiSubtypeProd R p T
  have he : e.toLinearMap.comp (LinearMap.pi a) = b := by
    apply LinearMap.ext
    intro w
    rw [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.piEquivPiSubtypeProd_apply]
    rfl
  refine ⟨and_congr (Module.Finite.equiv_iff (kerEquivOfComp (g := b) (LinearEquiv.refl R W) e he))
    (Module.Finite.equiv_iff (cokerEquivOfComp (g := b) (LinearEquiv.refl R W) e he)), ?_⟩
  rw [← he, index_equiv_comp]

end LinearMap
