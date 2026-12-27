/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Separating labelled orbits under integral powers

Use cyclic subgroup membership to test orbit separation. For a free action and a
generator of infinite order, pairwise separation is equivalent to injectivity of
the full integer-indexed family of translates.
-/

public section

namespace MulAction

variable {G : Type*} [Group G] {q a b : G}

/-- Two left multiplication orbits meet exactly when the quotient of their base
points belongs to the subgroup. -/
theorem disjoint_orbit_subgroup_iff (H : Subgroup G) :
    Disjoint (orbit H a) (orbit H b) ↔ a / b ∉ H := by
  have he : a ∈ orbit H b ↔ a / b ∈ H := by
    rw [orbit_subgroup_eq_rightCoset, mem_rightCoset_iff, div_eq_mul_inv, SetLike.mem_coe]
  constructor
  · exact fun h hm ↦ Set.disjoint_left.mp h (mem_orbit_self a) (he.mpr hm)
  · intro hn
    exact (orbit.eq_or_disjoint a b).resolve_left (fun h ↦ hn (he.mp (orbit_eq_iff.mp h)))

variable {ι X : Type*} [MulAction G X]

/-- Joint injectivity of integer translates consists of disjointness between labels and
injectivity on the individual labelled orbits. -/
theorem injective_zpow_smul_iff (t : ι → X) :
    Function.Injective (fun p : ι × ℤ ↦ q ^ p.2 • t p.1) ↔
      Pairwise (fun i j ↦ Disjoint (orbit (Subgroup.zpowers q) (t i))
        (orbit (Subgroup.zpowers q) (t j))) ∧
      ∀ i, Function.Injective (fun n : ℤ ↦ q ^ n • t i) := by
  have he (i : ι) : orbit (Subgroup.zpowers q) (t i) =
      Set.range (fun n : ℤ ↦ q ^ n • t i) :=
    Set.ext fun _ ↦ mem_orbit_zpowers_iff
  have hi (ht : ∀ i, Function.Injective (fun n : ℤ ↦ q ^ n • t i)) := by
    simpa only [Set.image_univ, Set.PairwiseDisjoint, Set.pairwise_univ, Set.univ_prod_univ,
      Set.injOn_univ] using Set.pairwiseDisjoint_image_right_iff
        (f := fun i (n : ℤ) ↦ q ^ n • t i) (s := Set.univ) (t := Set.univ) (fun i _ ↦ ht i)
  simp only [he]
  constructor
  · intro h
    have ht (i : ι) : Function.Injective (fun n : ℤ ↦ q ^ n • t i) :=
      fun m n heq ↦ congrArg Prod.snd (h (a₁ := (i, m)) (a₂ := (i, n)) heq)
    exact ⟨(hi ht).mpr h, ht⟩
  · exact fun ⟨hd, ht⟩ ↦ (hi ht).mp hd

/-- Distinct labels and distinct translates index distinct points for a free cyclic
action with disjoint orbits. -/
theorem injective_zpow_smul_iff_pairwise [IsCancelSMul (Subgroup.zpowers q) X]
    (t : ι → X) (hq : ¬IsOfFinOrder q) :
    Function.Injective (fun p : ι × ℤ ↦ q ^ p.2 • t p.1) ↔
      Pairwise (fun i j ↦ Disjoint (orbit (Subgroup.zpowers q) (t i))
        (orbit (Subgroup.zpowers q) (t j))) := by
  rw [injective_zpow_smul_iff]
  refine and_iff_left fun i m n he ↦ injective_zpow_iff_not_isOfFinOrder.mpr hq ?_
  exact congrArg Subtype.val (IsCancelSMul.right_cancel
    (⟨_, Subgroup.zpow_mem_zpowers q m⟩ : Subgroup.zpowers q)
    ⟨_, Subgroup.zpow_mem_zpowers q n⟩ (t i) he)

end MulAction
