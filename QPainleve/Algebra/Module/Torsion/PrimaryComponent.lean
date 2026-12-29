/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.PrimaryComponent

/-! # Separation of one primary component -/

public section

open Submodule

/-- Only coprimality with the chosen ideal is needed to separate its
primary component from the sum of the others. -/
theorem QPainleve.disjoint_primaryComponent_iSup_of_isCoprime {R ι : Type*} [CommRing R]
    (M : Type*) [AddCommMonoid M] [Module R M] {p : ι → Ideal R} (j : ι)
    (hp : ∀ i, i ≠ j → IsCoprime (p j) (p i)) :
    Disjoint ((p j).primaryComponent M) (⨆ i, ⨆ _ : i ≠ j, (p i).primaryComponent M) := by
  rw [iSup_subtype', Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp hx
  obtain ⟨s, hs⟩ := Ideal.exists_mem_torsionBySet_prod_of_mem_iSup_primaryComponent hx'
  refine Submodule.disjoint_def.mp (Submodule.disjoint_torsionBySet_ideal
    (Ideal.sup_multiset_prod_eq_top fun q hq ↦ ?_)) x hn hs
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hq
  exact (hp i i.property).pow_left.sup_eq
