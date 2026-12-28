/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Interval
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.ToricQConnection.Filtration.Universal
import QPainleve.LinearAlgebra.TensorProduct.Directed
import QPainleve.LinearAlgebra.TensorProduct.Submodule
import TauCeti.Algebra.Order.Pi
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.LinearAlgebra.TensorProduct.Directed
import TauCeti.LinearAlgebra.TensorProduct.Retraction

/-!
# Scalar extension of positive toric intersections

Finite systems of tensor relations lie in a larger positive window, where
the inclusion splits. Membership in the extended intersection can then be
checked by raising one bound at a time through the exact sequence of a grade.
-/

public section

open Module TensorProduct Submodule Submodule.IntersectionStep LinearMap

namespace QPainleve.ToricQConnection.Filtration.HasExpectedFibers

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {d r : ι → ℤ} {e : ℤ}
  (hf : HasExpectedFibers F d e) (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
  (hd : 0 ≤ d) (hr : r ⬝ᵥ d < e)

include hf ha hex hd hr

/-- A positive intersection remains embedded after tensoring by any module. -/
theorem injective_lTensor_intersectionStep (A : Type*) [AddCommMonoid A] [Module R A] :
    Function.Injective ((intersectionStep F r).subtype.lTensor A) := by
  apply injective_lTensor_subtype_of_fg (Module.Finite.iff_fg.mp (hf.finite r hr))
  intro Q hPQ hQ
  obtain ⟨h, hh⟩ := hQ.exists_le_of_le_iSup (antitone_intersectionStep F ha).directed_le
    (by rw [iSup_intersectionStep_eq_top ha hex]; exact le_top)
  let i := h ⊓ r
  have hle : Q ≤ intersectionStep F i :=
    hh.trans (antitone_intersectionStep F ha inf_le_left)
  obtain ⟨g, hg⟩ := hf.exists_leftInverse_inclusion ha
    (lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right (show i ≤ r from inf_le_right) hd) hr)
    hr (show i ≤ r from inf_le_right)
  have hc : (g ∘ₗ inclusion hle) ∘ₗ inclusion hPQ = LinearMap.id := hg
  have hleft : Function.LeftInverse (g ∘ₗ inclusion hle) (inclusion hPQ) :=
    fun x ↦ DFunLike.congr_fun hc x
  have hid : Function.LeftInverse (LinearMap.id : A →ₗ[R] A) (LinearMap.id : A →ₗ[R] A) :=
    fun _ ↦ rfl
  rw [LinearMap.lTensor_def]
  exact (TensorProduct.leftInverse_map hid hleft).injective

/-- Every step at or below a positive window also stays embedded after tensoring. -/
theorem injective_lTensor_step_of_le (A : Type*) [AddCommMonoid A] [Module R A]
    (j : ι) {s : ℤ} (hs : s ≤ r j) : Function.Injective ((F j s).subtype.lTensor A) := by
  classical
  refine injective_lTensor_step ha hex
    (fun _ h ↦ hf.injective_lTensor_intersectionStep ha hex hd h A) s ?_
  have hb : Nonempty (Bounds d j s 0 e) := by
    refine ⟨r ⊓ Function.update r j s, by simp [hs], ?_⟩
    rw [add_zero]
    exact lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right inf_le_left hd) hr
  exact fun _ ↦ exists_bounds_le_of_nonempty (fun i _ ↦ hd i) hb

omit hr in
/-- A second positive weight ensures purity at every step of the chosen label. -/
theorem isPure_step {j : ι} (hk : ∃ k, k ≠ j ∧ 0 < d k) (s : ℤ) :
    (F j s).subtype.IsPure := by
  rw [LinearMap.isPure_iff]
  intro A _ _
  exact injective_lTensor_step ha hex (fun _ h ↦
    hf.injective_lTensor_intersectionStep ha hex hd h A) s fun _ h ↦ exists_bounds_le hk h 0 e

variable (S : Type*) [Ring S] [Algebra R S]

private theorem mem_baseChange_next [DecidableEq ι] {j : ι}
    (hn : (r + Pi.single j 1) ⬝ᵥ d < e)
    {x : S ⊗[R] M} (hx : x ∈ (intersectionStep F r).baseChange S)
    (hj : x ∈ (F j (r j + 1)).baseChange S) :
    x ∈ (intersectionStep F (r + Pi.single j 1)).baseChange S := by
  let b : Bounds d j (r j) (d j) e :=
    ⟨r, rfl, by simpa [add_dotProduct, single_dotProduct] using hn⟩
  let L := F j (r j)
  let N := (F j (r j + 1)).comap L.subtype
  let u := inclusion (show intersectionStep F r ≤ L from intersectionStep_le F j)
  have hi := hf.injective_lTensor_step_of_le ha hex hd hr S j le_rfl
  obtain ⟨y, rfl⟩ := hx
  have hg := (finite_projective_grade ha hex (hd j) hf (r j)
    (fun _ ↦ exists_bounds_le_of_nonempty (fun i _ ↦ hd i) ⟨b⟩)).2.2.2 b
  have he' : (toGrade F (rfl : r j = r j)).lTensor S y = 0 := by
    rw [show toGrade F (rfl : r j = r j) = N.mkQ ∘ₗ u by ext x; rw [toGrade_apply]; rfl]
    have hle : F j (r j + 1) ≤ L := ha j (le_add_of_nonneg_right zero_le_one)
    rw [lTensor_comp, comp_apply, mkQ_lTensor_eq_zero_iff hle hi,
      ← comp_apply, ← lTensor_comp, subtype_comp_inclusion]
    exact hj
  obtain ⟨t, ht⟩ := (lTensor_exact S (exact_toGrade (ha j) (rfl : r j = r j)) hg y).mp he'
  refine ⟨t, ?_⟩
  rw [← ht, baseChange_eq_lTensor, baseChange_eq_lTensor, ← comp_apply, ← lTensor_comp]
  congr 2
  ext u
  exact (coe_nextInclusion (ha j) u).symm

/-- A positive intersection commutes with arbitrary scalar extension. -/
theorem baseChange_intersectionStep :
    (intersectionStep F r).baseChange S =
      intersectionStep (fun i n ↦ (F i n).baseChange S) r := by
  classical
  refine le_antisymm (le_intersectionStep_iff _ |>.mpr fun i ↦
    baseChange_mono S (intersectionStep_le F i)) ?_
  intro x hx
  obtain ⟨a, ha'⟩ := exists_mem_range_lTensor_subtype_of_directed
    (intersectionStep F) (antitone_intersectionStep F ha).directed_le
    (iSup_intersectionStep_eq_top ha hex) x
  let l := a ⊓ r
  let U := {h : ι → ℤ | h ∈ Set.Icc l r ∧ x ∈ (intersectionStep F h).baseChange S}
  have hu : U.Finite := (Set.finite_Icc l r).subset fun _ hu ↦ hu.1
  obtain ⟨b, ⟨⟨hl, hb⟩, hx'⟩, hmax⟩ := hu.exists_maximal
    ⟨l, ⟨le_rfl, inf_le_right⟩, baseChange_mono S (antitone_intersectionStep F ha inf_le_left) ha'⟩
  suffices r ≤ b from baseChange_mono S (antitone_intersectionStep F ha this) hx'
  intro j
  by_contra! h
  have hb' : b ≤ b + Pi.single j 1 :=
    le_add_of_nonneg_right (Pi.single_nonneg.mpr (one_pos.le : (0 : ℤ) ≤ 1))
  have he' : b + Pi.single j 1 ≤ r := by
    rw [← le_sub_iff_add_le', Pi.single_le_iff_of_nonneg (sub_nonneg.mpr hb), Pi.sub_apply,
      le_sub_iff_add_le']
    exact Int.add_one_le_of_lt h
  have hp := lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right he' hd) hr
  have ht := hf.mem_baseChange_next ha hex hd
    (lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right hb hd) hr) S hp hx'
    (baseChange_mono S (ha j (Int.add_one_le_of_lt h)) ((mem_intersectionStep _).mp hx j))
  have hm := hmax (show b + Pi.single j 1 ∈ U from ⟨⟨hl.trans hb', he'⟩, ht⟩) hb' j
  simp at hm

end QPainleve.ToricQConnection.Filtration.HasExpectedFibers
