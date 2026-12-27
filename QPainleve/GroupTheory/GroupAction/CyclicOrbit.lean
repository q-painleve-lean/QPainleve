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

/-- Two orbits under left multiplication by powers of `q` meet precisely when the
right quotient of their base points belongs to the cyclic subgroup. -/
theorem disjoint_orbit_zpowers_iff :
    Disjoint (orbit (Subgroup.zpowers q) a) (orbit (Subgroup.zpowers q) b) ↔
      a / b ∉ Subgroup.zpowers q := by
  have he : a ∈ orbit (Subgroup.zpowers q) b ↔ a / b ∈ Subgroup.zpowers q := by
    simp only [mem_orbit_zpowers_iff, smul_eq_mul, Subgroup.mem_zpowers_iff]
    exact exists_congr fun _ ↦ eq_div_iff_mul_eq'.symm
  constructor
  · exact fun h hm ↦ Set.disjoint_left.mp h (mem_orbit_self a) (he.mpr hm)
  · intro hn
    exact (orbit.eq_or_disjoint a b).resolve_left (fun h ↦ hn (he.mp (orbit_eq_iff.mp h)))

/-- Distinct labels and distinct translates index distinct points for a free cyclic
action with disjoint orbits. -/
theorem injective_zpow_smul_iff {ι X : Type*} [MulAction G X] [IsCancelSMul (Subgroup.zpowers q) X]
    (t : ι → X) (hq : ¬IsOfFinOrder q) :
    Function.Injective (fun p : ι × ℤ ↦ q ^ p.2 • t p.1) ↔
      Pairwise (fun i j ↦ Disjoint (orbit (Subgroup.zpowers q) (t i))
        (orbit (Subgroup.zpowers q) (t j))) := by
  constructor
  · intro h i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    obtain ⟨m, hm⟩ := mem_orbit_zpowers_iff.mp hi
    obtain ⟨n, hn⟩ := mem_orbit_zpowers_iff.mp hj
    exact hij (congrArg Prod.fst (h (a₁ := (i, m)) (a₂ := (j, n)) (hm.trans hn.symm)))
  · rintro h ⟨i, m⟩ ⟨j, n⟩ (he : q ^ m • t i = q ^ n • t j)
    by_cases hij : i = j
    · subst j
      exact Prod.ext rfl (injective_zpow_iff_not_isOfFinOrder.mpr hq
        (congrArg Subtype.val (IsCancelSMul.right_cancel
          (⟨_, Subgroup.zpow_mem_zpowers q m⟩ : Subgroup.zpowers q)
          ⟨_, Subgroup.zpow_mem_zpowers q n⟩ (t i) he)))
    exact (Set.disjoint_iff_forall_ne.mp (h hij)
      (mem_orbit_zpowers_iff.mpr ⟨m, rfl⟩) (mem_orbit_zpowers_iff.mpr ⟨n, rfl⟩) he).elim

end MulAction
