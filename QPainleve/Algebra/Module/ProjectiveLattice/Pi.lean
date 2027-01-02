/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
import TauCeti.LinearAlgebra.Pi

/-! # Products of projective lattices in a fixed decomposition -/

public noncomputable section

namespace TauCeti.ProjectiveLattice

variable {B K ι : Type*} [CommRing B] [CommRing K] [Algebra B K]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module B (V i)] [∀ i, Module K (V i)]
    [∀ i, IsScalarTower B K (V i)] [Finite ι] (L : ∀ i, ProjectiveLattice B K (V i))

/-- The projective lattice obtained by imposing each of a finite family
of lattice bounds on the corresponding factor. -/
def pi : ProjectiveLattice B K (∀ i, V i) where
  toSubmodule := Submodule.pi Set.univ fun i ↦ (L i).toSubmodule
  fg := Module.Finite.iff_fg.mp
    (Module.Finite.equiv (Submodule.piEquiv fun i ↦ (L i).toSubmodule).symm)
  projective := Module.Projective.of_equiv
    (Submodule.piEquiv fun i ↦ (L i).toSubmodule).symm
  span_eq_top := Submodule.span_pi_eq_top fun i ↦ (L i).span_eq_top

@[simp] theorem toSubmodule_pi :
    (pi L).toSubmodule = Submodule.pi Set.univ fun i ↦ (L i).toSubmodule := by rfl

@[simp] theorem mem_pi {x : ∀ i, V i} : x ∈ pi L ↔ ∀ i, x i ∈ L i := by
  rw [← mem_toSubmodule, toSubmodule_pi]
  simp [Submodule.mem_pi]

@[simp] theorem pi_le_pi_iff {L K' : ∀ i, ProjectiveLattice B K (V i)} :
    pi L ≤ pi K' ↔ ∀ i, L i ≤ K' i := by
  change Set.pi Set.univ (fun i ↦ (L i : Set (V i))) ⊆
    Set.pi Set.univ (fun i ↦ (K' i : Set (V i))) ↔ _
  rw [Set.univ_pi_subset_univ_pi_iff, or_iff_left]
  · exact Iff.rfl
  · rintro ⟨i, hi⟩
    exact (show (L i : Set (V i)).Nonempty from ⟨0, zero_mem (L i)⟩).ne_empty hi

end TauCeti.ProjectiveLattice
