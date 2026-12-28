/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Relation
public import TauCeti.LinearAlgebra.Pi.RestrictProj
import QPainleve.Algebra.Module.Submodule.Pi

/-! # Invariant submodules split by distinct Laurent slopes

To recover one coordinate of an element, successively kill all the
other coordinates. At each step the module on which the previously
removed coordinates vanish is again invariant in both directions.
-/

public section

open scoped LaurentSeries PowerSeries
open Function Submodule LinearMap

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    {F : ∀ i, M i →+ M i} {s : ι → ℚ}
    (hs : ∀ i, HasLatticeSlope R (F i) (s i)) (hi : ∀ i, Injective (F i))
    {S : Submodule R⸨X⸩ (∀ i, M i)}
    (hS : (fun x i ↦ F i (x i)) '' (S : Set (∀ i, M i)) = S)

include hS

/-- Preserve the specified component and annihilate any finite collection
of components whose slopes differ from it. -/
private theorem exists_eq_zero_of_ne (j : ι) (I : Finset ι)
    (hs : ∀ k ∈ insert j (I : Set ι), HasLatticeSlope R (F k) (s k))
    (hi : ∀ k ∈ insert j (I : Set ι), Injective (F k)) (hne : ∀ i ∈ I, s i ≠ s j)
    {x : ∀ i, M i} (hx : x ∈ S) :
    ∃ y ∈ S, y j = x j ∧ ∀ i ∈ I, y i = 0 := by
  classical
  induction I using Finset.induction_on generalizing S x with
  | empty => exact ⟨x, hx, rfl, by simp⟩
  | @insert i I _ ih =>
    let T := fun (y : ∀ i, M i) k ↦ F k (y k)
    have ht : Set.MapsTo T S S := Set.mapsTo_iff_image_subset.mpr hS.le
    let A : S → S := ht.restrict T _ _
    have ha : Surjective A := ht.restrict_surjective_iff.mpr hS.ge
    let p (k : ι) := (proj k : (∀ i, M i) →ₗ[R⸨X⸩] M k) ∘ₗ S.subtype
    have hp (k : ι) : Semiconj (p k) A (F k) := fun _ ↦ rfl
    have hi' : i ∈ insert j (↑(insert i I) : Set ι) := Or.inr (Finset.mem_insert_self ..)
    have hj : j ∈ insert j (↑(insert i I) : Set ι) := Or.inl rfl
    have he := (hs i hi').map_ker_eq_range (G := F j) (hs j hj)
      (hne i (Finset.mem_insert_self ..)) (hi i hi') (hi j hj) ha (hp i) (hp j)
    have hmem : x j ∈ (ker (p i)).map (p j) := by
      rw [he]
      exact ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨z, hzi, hj'⟩ := hmem
    have hP := image_inf_ker_proj hS i (fun _ ↦ map_eq_zero_iff (F i) (hi i hi'))
    have hsub : insert j (I : Set ι) ⊆ insert j (↑(insert i I) : Set ι) :=
      Set.insert_subset_insert (Finset.coe_subset.mpr (Finset.subset_insert ..))
    obtain ⟨y, ⟨hy, hyi⟩, hj, hz⟩ := ih hP (fun k hk ↦ hs k (hsub hk))
      (fun k hk ↦ hi k (hsub hk)) (fun k hk ↦ hne k (Finset.mem_insert_of_mem hk))
      (show z.val ∈ S ⊓ ker (proj i) from ⟨z.property, hzi⟩)
    refine ⟨y, hy, hj.trans hj', fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact mem_ker.mp hyi
    · exact hz k hk

/-- Two finite sets of coordinates with disjoint slope sets can be
prescribed independently, allowing repetitions within each set. -/
theorem exists_eqOn_zero (I J : Finset ι)
    (hs : ∀ k ∈ (I : Set ι) ∪ J, HasLatticeSlope R (F k) (s k))
    (hi : ∀ k ∈ (I : Set ι) ∪ J, Injective (F k)) (hne : ∀ i ∈ I, ∀ j ∈ J, s i ≠ s j)
    {x : ∀ i, M i} (hx : x ∈ S) :
    ∃ y ∈ S, (∀ j ∈ J, y j = x j) ∧ ∀ i ∈ I, y i = 0 := by
  classical
  induction J using Finset.induction_on generalizing S x with
  | empty => exact ⟨0, zero_mem _, by simp, fun _ _ ↦ rfl⟩
  | @insert j J _ ih =>
    have h₁ : insert j (I : Set ι) ⊆ (I : Set ι) ∪ ↑(insert j J) :=
      Set.insert_subset (Or.inr (Finset.mem_insert_self ..)) Set.subset_union_left
    have h₂ : (I : Set ι) ∪ J ⊆ (I : Set ι) ∪ ↑(insert j J) :=
      Set.union_subset_union_right _ (Finset.coe_subset.mpr (Finset.subset_insert ..))
    obtain ⟨z, hz, hj, hz'⟩ := exists_eq_zero_of_ne hS j I
      (fun i h ↦ hs i (h₁ h)) (fun i h ↦ hi i (h₁ h))
      (fun i hi ↦ hne i hi j (Finset.mem_insert_self ..)) hx
    have h : x - z ∈ S ⊓ ker (proj j) :=
      ⟨S.sub_mem hx hz, mem_ker.mpr (sub_eq_zero.mpr hj.symm)⟩
    obtain ⟨w, ⟨hw, hwj⟩, hw', hw''⟩ := ih
      (image_inf_ker_proj hS j (fun _ ↦ map_eq_zero_iff (F j)
        (hi j (Or.inr (Finset.mem_insert_self ..)))))
      (fun i h ↦ hs i (h₂ h)) (fun i h ↦ hi i (h₂ h))
      (fun i hi k hk ↦ hne i hi k (Finset.mem_insert_of_mem hk)) h
    refine ⟨w + z, S.add_mem hw hz, ?_, ?_⟩
    · intro k hk
      rw [Pi.add_apply]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [show w k = 0 from mem_ker.mp hwj, zero_add, hj]
      · rw [hw' k hk, Pi.sub_apply, sub_add_cancel]
    · intro i hi
      rw [Pi.add_apply, hw'' i hi, hz' i hi, zero_add]

include hs hi

variable [Finite ι]

/-- Every invariant submodule is preserved by the projection onto any
union of slope classes. This retains the full component at a repeated slope. -/
theorem mapsTo_restrictProj (U : Set ℚ) [DecidablePred fun i ↦ s i ∈ U] :
    Set.MapsTo (TauCeti.restrictProj R⸨X⸩ (M := M) (fun i ↦ s i ∈ U)) S S := by
  classical
  let := Fintype.ofFinite ι
  intro x hx
  obtain ⟨y, hy, h₁, h₂⟩ := exists_eqOn_zero hS
    (Finset.univ.filter fun i ↦ s i ∉ U) (Finset.univ.filter fun i ↦ s i ∈ U)
    (fun i _ ↦ hs i) (fun i _ ↦ hi i)
    (fun _ hi _ hj e ↦ (Finset.mem_filter.mp hi).2 (e.symm ▸ (Finset.mem_filter.mp hj).2)) hx
  have e : TauCeti.restrictProj R⸨X⸩ (M := M) (fun i ↦ s i ∈ U) x = y := by
    funext i
    rw [TauCeti.restrictProj_apply]
    split
    · exact (h₁ i (by simp [*])).symm
    · exact (h₂ i (by simp [*])).symm
  rw [e]
  exact hy

/-- An invariant submodule is the sum of its intersections with the ranges of
the slope projectors. All coordinates with the same slope stay together. -/
theorem eq_iSup_inf_range :
    S = ⨆ r : ℚ, S ⊓ LinearMap.range
      (TauCeti.restrictProj R⸨X⸩ (M := M) (fun i ↦ s i ∈ ({r} : Set ℚ))) := by
  classical
  let := Fintype.ofFinite ι
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
  intro x hx
  let e (r : ℚ) := TauCeti.restrictProj R⸨X⸩ (M := M) (fun i ↦ s i ∈ ({r} : Set ℚ))
  have he : ∑ r ∈ Finset.univ.image s, e r x = x := by
    funext i
    simp only [Finset.sum_apply, e, TauCeti.restrictProj_apply, Set.mem_singleton_iff,
      Finset.sum_ite_eq]
    simp
  rw [← he]
  exact Submodule.sum_mem _ fun r _ ↦
    Submodule.mem_iSup_of_mem r ⟨mapsTo_restrictProj hs hi hS {r} hx, x, rfl⟩

/-- Every invariant submodule of a finite product of distinct slopes is
the product of its projections. -/
theorem eq_pi_of_injective (hne : Injective s) :
    S = Submodule.pi Set.univ (fun i ↦ S.map (proj i)) := by
  classical
  let := Fintype.ofFinite ι
  apply le_antisymm
  · intro x hx
    rw [mem_pi]
    exact fun i _ ↦ ⟨x, hx, rfl⟩
  rw [← iSup_map_single]
  refine iSup_le fun j ↦ map_le_iff_le_comap.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hp := mapsTo_restrictProj hs hi hS {s j} hx
  have he : TauCeti.restrictProj R⸨X⸩ (M := M) (fun i ↦ s i ∈ ({s j} : Set ℚ)) x =
      Pi.single j (x j) := by
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simp [hne.eq_iff, h]
  rw [he] at hp
  exact hp

end QPainleve.LaurentSeries.HasLatticeSlope
