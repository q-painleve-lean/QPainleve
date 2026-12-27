/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.Algebra.Module.Filtration.Approximation

/-!
# Comparing simultaneous bounds one step apart

The second bound can also be lower at some indices. These indices contribute
nothing to the subquotient. Their lower grades still matter for lifting.
-/

public noncomputable section

namespace Submodule.IntersectionStep

open Subquotient

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (F : ι → ℤ → Submodule R M) (h k : ι → ℤ) (ha : ∀ i, Antitone (F i))

/-- Restrict a class to the grades at the indices where the bound increased. -/
def gradeRestriction (ha : ∀ i, Antitone (F i)) :
    (intersectionStep F h).Subquotient (intersectionStep F k) →ₗ[R]
      ∀ i : {j // h j < k j}, (F i (h i)).Subquotient (F i (h i + 1)) :=
  LinearMap.pi fun i ↦ Subquotient.map LinearMap.id (intersectionStep_le F (h := h) i)
    ((intersectionStep_le F (h := k) i).trans (ha i (Int.add_one_le_of_lt i.property)))

@[simp] theorem gradeRestriction_mk (x : intersectionStep F h) (i : {j // h j < k j}) :
    gradeRestriction F h k ha (Quotient.mk x) i = toGrade F (j := i.val) rfl x := by
  simp [gradeRestriction]

/-- At most one step may be lost at any index. There is no lower bound on
the change in the opposite direction. -/
theorem gradeRestriction_injective (hk : ∀ i, k i ≤ h i + 1) :
    Function.Injective (gradeRestriction F h k ha) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ x
  rw [mk_eq_zero_iff, mem_intersectionStep]
  intro i
  rcases le_or_gt (k i) (h i) with hi | hi
  · exact ha i hi (intersectionStep_le F i y.property)
  have he := congrFun hx ⟨i, hi⟩
  rw [gradeRestriction_mk, toGrade_apply, Pi.zero_apply, mk_eq_zero_iff] at he
  exact ha i (hk i) he

/-- Each component sees the scalar on its own grade. The grades need not
be separated for this intertwining identity. -/
theorem gradeRestriction_map_apply {D : M →ₗ[R] M}
    (hh : intersectionStep F h ≤ (intersectionStep F h).comap D)
    (hk : intersectionStep F k ≤ (intersectionStep F k).comap D)
    (x : (intersectionStep F h).Subquotient (intersectionStep F k))
    (i : {j // h j < k j}) {r : R}
    (hc : ∀ y ∈ intersectionStep F h, D y - r • y ∈ F i (h i + 1)) :
    gradeRestriction F h k ha (Subquotient.map D hh hk x) i =
      r • gradeRestriction F h k ha x i := by
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ x
  rw [map_mk, gradeRestriction_mk, gradeRestriction_mk, toGrade_apply, toGrade_apply,
    ← Quotient.mk_smul, mk_eq_mk_iff]
  exact hc y y.property

section Exhaustive

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V] [Finite ι]
  {P : ι → ℤ → Submodule S V} {D : Module.End S V} {e : ι → ℤ → S}
  (hp : ∀ i, Antitone (P i)) (hx : ∀ i, ⨆ n, P i n = ⊤)
  (hc : ∀ i n, ∀ x ∈ P i n, D x - e i n • x ∈ P i (n + 1))

include hp hx hc in
/-- If a grade is separated from the grades below the other bounds, a
representative can meet those bounds simultaneously. -/
theorem exists_toGrade_eq (h r : ι → ℤ) (i : ι)
    (hr : ∀ j, j ≠ i → h j ≤ r j)
    (hs : ∀ j, j ≠ i → ∀ m < r j, IsUnit (e j m - e i (h i)))
    (y : (P i (h i)).Subquotient (P i (h i + 1))) :
    ∃ x : intersectionStep P h, toGrade P (j := i) rfl x = y ∧
      ∀ j, j ≠ i → x.val ∈ P j (r j) := by
  classical
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ y
  obtain ⟨b, hb⟩ := exists_mem_intersectionStep_of_iSup_eq_top hp hx y.val
  obtain ⟨z, hz, ho⟩ := Module.End.exists_single_approximation_of_mem hp hc (b := b) i
    (fun j ↦ if j = i then h i + 1 else r j) y.property
    (fun j _ ↦ intersectionStep_le P j hb) (by
      intro j hj m hm n hn
      simp only [Set.mem_Ico, ite_true] at hn
      obtain rfl : h i = n := by omega
      exact hs j hj m (by simpa [hj] using hm))
  simp only [ite_true] at hz
  have hoff (j : ι) (hj : j ≠ i) : z ∈ P j (r j) := by simpa [hj] using ho j hj
  have hm : z ∈ intersectionStep P h := by
    rw [mem_intersectionStep]
    intro j
    by_cases hj : j = i
    · subst j
      simpa using (P i (h i)).sub_mem y.property (hp i (by omega : h i ≤ h i + 1) hz)
    exact hp j (hr j hj) (hoff j hj)
  refine ⟨⟨z, hm⟩, ?_, hoff⟩
  rw [toGrade_apply, eq_comm, mk_eq_mk_iff]
  exact hz

include hx hc in
/-- The subquotient for a mixed change of bounds splits into the rising grades.
Only those labels need separation from grades below the new bounds. -/
theorem gradeRestriction_bijective_of_separated (h k : ι → ℤ)
    (hk : ∀ i, k i ≤ h i + 1)
    (hs : ∀ i, h i < k i → ∀ j, j ≠ i → ∀ m < max (h j) (k j),
      IsUnit (e j m - e i (h i))) :
    Function.Bijective (gradeRestriction P h k hp) := by
  classical
  let _ := Fintype.ofFinite {i // h i < k i}
  refine ⟨gradeRestriction_injective P h k hp hk, fun y ↦ ?_⟩
  choose x he ho using fun i : {i // h i < k i} ↦
    exists_toGrade_eq hp hx hc h (fun j ↦ max (h j) (k j)) i
      (fun _ _ ↦ le_max_left ..) (hs i i.property) (y i)
  refine ⟨Quotient.mk (∑ i, x i), ?_⟩
  funext i
  rw [gradeRestriction_mk, map_sum, Finset.sum_eq_single i, he]
  · intro j _ hj
    rw [toGrade_apply, mk_eq_zero_iff]
    exact hp i (le_max_of_le_right (Int.add_one_le_of_lt i.property))
      (ho j i fun h ↦ hj (Subtype.ext h.symm))
  · simp

end Exhaustive

end Submodule.IntersectionStep
