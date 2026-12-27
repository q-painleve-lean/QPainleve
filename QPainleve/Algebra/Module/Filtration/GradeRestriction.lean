/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Pi
import QPainleve.Algebra.Module.Filtration.Approximation
import QPainleve.LinearAlgebra.Quotient.Subquotient.Simultaneous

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

private def risingGrades (ha : ∀ i, Antitone (F i)) :
    (∀ i, (F i (h i)).Subquotient (F i (k i))) →ₗ[R]
      ∀ i : {j // h j < k j}, (F i (h i)).Subquotient (F i (h i + 1)) :=
  LinearMap.pi fun i ↦ (Subquotient.map LinearMap.id le_rfl
    (ha i (Int.add_one_le_of_lt i.property))).comp (LinearMap.proj i.val)

private theorem risingGrades_bijective (hk : ∀ i, k i ≤ h i + 1) :
    Function.Bijective (risingGrades F h k ha) := by
  have (i : {j // ¬h j < k j}) : Unique ((F i (h i)).Subquotient (F i (k i))) := by
    have := (Subquotient.subsingleton_iff ..).mpr (ha i (le_of_not_gt i.property))
    exact _root_.uniqueOfSubsingleton 0
  let e (i : {j // h j < k j}) :
      (F i (h i)).Subquotient (F i (k i)) ≃ₗ[R] (F i (h i)).Subquotient (F i (h i + 1)) :=
    LinearEquiv.ofBijective
      (Subquotient.map LinearMap.id le_rfl (ha i (Int.add_one_le_of_lt i.property)))
      ⟨(map_injective_iff ..).mpr
          (by rw [comap_id]; exact inf_le_of_right_le (ha i (hk i))),
        (map_surjective_iff ..).mpr (by rw [Submodule.map_id]; exact le_sup_left)⟩
  let E := ((LinearEquiv.piEquivPiSubtypeProd R (fun j ↦ h j < k j)
    fun i ↦ (F i (h i)).Subquotient (F i (k i))).trans
      (LinearEquiv.prodUnique.trans (LinearEquiv.piCongrRight e)))
  suffices he : ⇑(risingGrades F h k ha) = ⇑E by rw [he]; exact E.bijective
  funext x i
  simp only [E, LinearEquiv.trans_apply, LinearEquiv.piEquivPiSubtypeProd_apply,
    LinearEquiv.prodUnique_apply, LinearEquiv.piCongrRight_apply]
  rfl

/-- Restrict a class to the grades at the indices where the bound increased. -/
def gradeRestriction (ha : ∀ i, Antitone (F i)) :
    (intersectionStep F h).Subquotient (intersectionStep F k) →ₗ[R]
      ∀ i : {j // h j < k j}, (F i (h i)).Subquotient (F i (h i + 1)) :=
  (risingGrades F h k ha).comp ((simultaneous (fun i ↦ F i (h i)) (fun i ↦ F i (k i))).comp
    (subquotientEquivOfEq _ _ _ _ (intersectionStep_def F k)
      (intersectionStep_def F h)).toLinearMap)

@[simp] theorem gradeRestriction_mk (x : intersectionStep F h) (i : {j // h j < k j}) :
    gradeRestriction F h k ha (Quotient.mk x) i = toGrade F (j := i.val) rfl x := by
  rw [gradeRestriction, LinearMap.comp_apply, risingGrades, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, subquotientEquivOfEq_mk,
    simultaneous_mk, map_mk, toGrade_apply]
  rfl

/-- At most one step may be lost at any index. There is no lower bound on
the change in the opposite direction. -/
theorem gradeRestriction_injective (hk : ∀ i, k i ≤ h i + 1) :
    Function.Injective (gradeRestriction F h k ha) := by
  exact (risingGrades_bijective F h k ha hk).1.comp ((simultaneous_injective _ _).comp
    (subquotientEquivOfEq _ _ _ _ (intersectionStep_def F k) (intersectionStep_def F h)).injective)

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
      exact hs j hj m (by simpa [hj] using hm.2))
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
  suffices hi : IndependentLifts (fun i ↦ P i (h i)) (fun i ↦ P i (k i)) by
    have he := (subquotientEquivOfEq _ _ _ _ (intersectionStep_def P k)
      (intersectionStep_def P h)).surjective
    exact ⟨gradeRestriction_injective P h k hp hk, (risingGrades_bijective P h k hp hk).2.comp
      (((simultaneous_surjective_iff _ _).mpr hi).comp he)⟩
  rw [independentLifts_iff]
  intro i
  rcases le_or_gt (k i) (h i) with hi | hi
  · exact (hp i hi).trans le_sup_right
  intro x hx'
  obtain ⟨y, hy, ho⟩ := exists_toGrade_eq hp hx hc h (fun j ↦ max (h j) (k j)) i
    (fun _ _ ↦ le_max_left ..) (hs i hi) (Quotient.mk ⟨x, hx'⟩)
  rw [toGrade_apply, eq_comm, mk_eq_mk_iff] at hy
  refine mem_sup.mpr ⟨y.val, ⟨(intersectionStep_def P h) ▸ y.property, ?_⟩,
    x - y.val, hp i (hk i) hy, by abel⟩
  exact (mem_iInf _).mpr fun j ↦ (mem_iInf _).mpr fun hj ↦
    hp j (le_max_right ..) (ho j hj)

end Exhaustive

end Submodule.IntersectionStep
