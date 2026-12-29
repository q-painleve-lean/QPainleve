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
  obtain ⟨s, hs⟩ := Ideal.exists_mem_torsionBySet_prod_of_mem_iSup_primaryComponent hx'
  -- Package the finitely many factors killing x as one ideal. They need not
  -- be pairwise coprime, but their product is coprime to the chosen ideal.
  let J := (s.map fun i ↦ p i.val).prod
  have hJ : IsCoprime (p j) J := by
    refine Ideal.isCoprime_iff_sup_eq.mpr (Ideal.sup_multiset_prod_eq_top fun q hq ↦ ?_)
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hq
    exact (hp i i.property).sup_eq
  let q : Bool → Ideal R := fun b ↦ if b then p j else J
  have hq : Pairwise (fun i k ↦ IsCoprime (q i) (q k)) := by
    simp [Pairwise, q, hJ, hJ.symm]
  have hd := (Ideal.iSupIndep_primaryComponent_of_pairwise_isCoprime
    (M := M) (p := q) hq).pairwiseDisjoint (show true ≠ false by decide)
  exact Submodule.disjoint_def.mp hd x hx
    ((Ideal.primaryComponent_mem M J x).mpr ⟨1, by rw [pow_one]; exact hs⟩)
