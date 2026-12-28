/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import QPainleve.Data.Set.Function
import Mathlib.Data.Set.Finite.Lattice

/-!
# Products of modules, coordinatewise equivalences and increasing unions
-/

public section

namespace LinearEquiv

variable {I R : Type*} [Semiring R] {V W : I → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- Coordinatewise equivalences preserve and reflect vanishing on the prescribed
set of indices. This includes the tails corresponding to regular lattices and their shifts. -/
theorem bijOn_piCongrRight_zero (e : ∀ i, V i ≃ₗ[R] W i) (s : Set I) :
    Set.BijOn (LinearEquiv.piCongrRight e) {x | ∀ i ∈ s, x i = 0} {y | ∀ i ∈ s, y i = 0} := by
  apply Equiv.bijOn_piCongrRight (fun i ↦ (e i).toEquiv) s (fun _ ↦ {0}) (fun _ ↦ {0})
  intro i _
  exact (e i).toEquiv.bijOn fun x ↦ by simp

end LinearEquiv

namespace Submodule

/-- Finite products commute with increasing unions of submodules, including
the empty product. -/
theorem iSup_pi_of_monotone {ι R : Type*} [Finite ι] [Semiring R]
    {J : Type*} [LinearOrder J] [Nonempty J]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (G : ∀ i, J → Submodule R (V i)) (hm : ∀ i, Monotone (G i)) :
    (⨆ j, Submodule.pi Set.univ fun i ↦ G i j) =
      Submodule.pi Set.univ fun i ↦ ⨆ j, G i j := by
  have hd : Monotone fun j ↦ Submodule.pi Set.univ fun i ↦ G i j :=
    fun _ _ h ↦ pi_mono fun i _ ↦ hm i h
  apply SetLike.coe_injective
  rw [coe_iSup_of_directed _ hd.directed_le]
  change (⋃ j, Set.univ.pi fun i ↦ (G i j : Set (V i))) =
    Set.univ.pi fun i ↦ (↑(⨆ j, G i j) : Set (V i))
  rw [Set.iUnion_univ_pi_of_monotone (s := fun i j ↦ (G i j : Set (V i)))
    fun i a b h ↦ hm i h]
  simp only [coe_iSup_of_directed _ (hm _).directed_le]

end Submodule
