/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.GroupAction.OrbitJump
import Mathlib.Data.Set.Finite.Lattice

/-!
# Simultaneous modifications on separated orbits

The centres `ξ j` label disjoint orbits of a multiplier `q`. A translation by `d j`
changes the centre to `q^(-d j) • ξ j`. We assemble the single-orbit translations into
a family on the actual space of points, prove finite support, and identify composition
using the updated centres.
-/

public noncomputable section

namespace MulAction

variable {ι G H α X : Type*} [Group G] [Group H] [MulAction G α] [MulAction H X]
    (q : H) (ξ : ι → X) (F : ι → G) (d e : ι → ℤ) (L : X → α)

/-- Translate the family on the orbit of each centre by the specified displacement.
The parametrisation is assumed injective in the API to make the value on each orbit
unambiguous. Off the designated orbits keep the given family. -/
def orbitModification (x : X) : α :=
  Function.extend (fun p : ι × ℤ ↦ q ^ p.2 • ξ p.1)
    (fun p ↦ orbitShift (F p.1) (d p.1) (fun n ↦ L (q ^ n • ξ p.1)) p.2) L x

variable {q ξ} (hinj : Function.Injective (fun p : ι × ℤ ↦ q ^ p.2 • ξ p.1))

/-- The orbit coordinate formula of a simultaneous modification. -/
theorem orbitModification_apply (hinj : Function.Injective (fun p : ι × ℤ ↦ q ^ p.2 • ξ p.1))
    (j : ι) (i : ℤ) :
    orbitModification q ξ F d L (q ^ i • ξ j) = F j ^ d j • L (q ^ (i + d j) • ξ j) :=
  hinj.extend_apply _ _ (j, i)

/-- A site away from all labelled orbits is untouched. -/
theorem orbitModification_of_notMem {x : X}
    (hx : x ∉ Set.range (fun p : ι × ℤ ↦ q ^ p.2 • ξ p.1)) :
    orbitModification q ξ F d L x = L x :=
  Function.extend_apply' _ _ _ hx

include hinj

/-- Recentring the labelled orbits preserves the disjointness and freeness
assumption needed for subsequent modifications. -/
theorem injective_recenter_orbit :
    Function.Injective (fun p : ι × ℤ ↦ q ^ p.2 • (q ^ (-d p.1) • ξ p.1)) := by
  let e := Equiv.prodCongrRight (fun j ↦ Equiv.subRight (d j))
  simp only [← mul_smul, ← zpow_add, ← sub_eq_add_neg]
  exact hinj.comp e.injective

/-- At the new centre the family has a constant change of chart at every index. -/
theorem orbitModification_recenter (j : ι) (i : ℤ) :
    orbitModification q ξ F d L (q ^ i • (q ^ (-d j) • ξ j)) =
      F j ^ d j • L (q ^ i • ξ j) := by
  rw [← mul_smul, ← zpow_add, ← sub_eq_add_neg, orbitModification_apply F _ _ hinj, sub_add_cancel]

/-- After centring at the new positions, the same edge condition holds. -/
theorem orbitModification_hasJumpAt (j : ι) {s : ℤ}
    (hj : HasJumpAt (F j) (fun i : ℤ ↦ L (q ^ i • ξ j)) s) :
    HasJumpAt (F j) (fun i : ℤ ↦
      orbitModification q ξ F d L (q ^ i • (q ^ (-d j) • ξ j))) s := by
  have he (i : ℤ) : q ^ i • (q ^ (-d j) • ξ j) = q ^ (i - d j) • ξ j := by
    rw [← mul_smul, ← zpow_add, sub_eq_add_neg]
  simp only [he, orbitModification_apply F d L hinj]
  exact hj.shift_recenter (d j)

/-- Zero displacement is the identity on the complete family. -/
theorem orbitModification_zero : orbitModification q ξ F 0 L = L := by
  funext x
  by_cases hx : x ∈ Set.range (fun p : ι × ℤ ↦ q ^ p.2 • ξ p.1)
  · obtain ⟨⟨j, i⟩, rfl⟩ := hx
    simp [orbitModification_apply F _ L hinj]
  exact orbitModification_of_notMem _ _ _ hx

/-- Composition uses the translated centres for the second modification.
The comparison is an equality of families in the original coordinates. -/
theorem orbitModification_add :
    orbitModification q ξ F (d + e) L =
      orbitModification q (fun j ↦ q ^ (-d j) • ξ j) F e (orbitModification q ξ F d L) := by
  let ξ' : ι → X := fun j ↦ q ^ (-d j) • ξ j
  have he (j : ι) (i : ℤ) : q ^ i • ξ' j = q ^ (i - d j) • ξ j := by
    rw [show ξ' j = _ from rfl, ← mul_smul, ← zpow_add, sub_eq_add_neg]
  have hi : Function.Injective (fun p : ι × ℤ ↦ q ^ p.2 • ξ' p.1) :=
    injective_recenter_orbit d hinj
  funext x
  by_cases hx : x ∈ Set.range (fun p : ι × ℤ ↦ q ^ p.2 • ξ p.1)
  · obtain ⟨⟨j, i⟩, rfl⟩ := hx
    dsimp only
    rw [orbitModification_apply F _ L hinj, ← show q ^ (i + d j) • ξ' j = q ^ i • ξ j by
      rw [he, add_sub_cancel_right], orbitModification_apply F _ _ hi, he,
      orbitModification_apply F _ _ hinj, ← mul_smul, ← zpow_add, Pi.add_apply, add_comm (e j)]
    rw [sub_add_cancel, add_assoc]
  · have hn : x ∉ Set.range (fun p : ι × ℤ ↦ q ^ p.2 • ξ' p.1) := by
      rintro ⟨⟨j, i⟩, rfl⟩
      exact hx ⟨(j, i - d j), (he j i).symm⟩
    rw [orbitModification_of_notMem _ _ _ hx,
      orbitModification_of_notMem _ _ _ hn, orbitModification_of_notMem _ _ _ hx]

/-- Equivariant maps on the fibres respect the modification at all sites, including
the ones outside the chosen orbits. -/
theorem orbitModification_map {T Y : Type*} [Group T] [MulAction T Y] {D : ι → T}
    (f : α → Y) (hf : ∀ j x, f (F j • x) = D j • f x) :
    f ∘ orbitModification q ξ F d L = orbitModification q ξ D d (f ∘ L) := by
  funext x
  by_cases hx : x ∈ Set.range (fun p : ι × ℤ ↦ q ^ p.2 • ξ p.1)
  · obtain ⟨⟨j, i⟩, rfl⟩ := hx
    dsimp only [Function.comp_apply]
    rw [orbitModification_apply F _ _ hinj, orbitModification_apply D _ _ hinj]
    exact congrFun (orbitShift_map f (hf j) (d j) (fun n : ℤ ↦ L (q ^ n • ξ j))) i
  simp only [Function.comp_apply, orbitModification_of_notMem _ _ _ hx]

/-- With finitely many single-jump orbits only finitely many sites change. -/
theorem finite_orbitModification [Finite ι]
    (hj : ∀ j, HasJumpAt (F j) (fun i : ℤ ↦ L (q ^ i • ξ j)) 0) :
    Set.Finite {x | orbitModification q ξ F d L x ≠ L x} := by
  apply (Set.finite_iUnion (fun j ↦
    ((Finset.Ioc (min 0 (-d j)) (max 0 (-d j))).finite_toSet.image
      (fun i : ℤ ↦ q ^ i • ξ j)))).subset
  intro x hx
  by_cases hm : x ∈ Set.range (fun p : ι × ℤ ↦ q ^ p.2 • ξ p.1)
  · obtain ⟨⟨j, i⟩, rfl⟩ := hm
    refine Set.mem_iUnion.mpr ⟨j, i, ?_, rfl⟩
    by_contra hn
    have hu := (hj j).shift_eq_of_notMem (d j) (i := i) (by simpa using hn)
    exact hx ((orbitModification_apply F _ L hinj j i).trans hu)
  exact (hx (orbitModification_of_notMem F d L hm)).elim

end MulAction
