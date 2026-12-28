/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Filtration.Windows
import QPainleve.RingTheory.LocalProperties.Fiber.Disjoint
import QPainleve.ToricQConnection.Filtration.Universal

/-!
# Detecting vanishing of filtration windows on closed fibres

Lowering two different bounds writes an arbitrary window as an intersection
of two positive windows inside a third. The sum map from the first two
into the third splits if their images are disjoint on closed fibres.
In particular, checking the negative windows needs no quantification over
general base changes. The test does not impose vanishing at Euler characteristic zero.
-/

public section

open Submodule

namespace QPainleve.ToricQConnection

universe u

variable {ι : Type*} [Fintype ι] {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {F : ι → ℤ → Submodule R M} {d : ι → ℤ} {e : ℤ}

namespace Filtration

/-- Two distinct positive weights suffice to write any tuple as the
pointwise maximum of two tuples of degree below a given threshold. -/
theorem exists_sup_of_lt (h₂ : ∃ j k, j ≠ k ∧ 0 < d j ∧ 0 < d k) (h : ι → ℤ) (e : ℤ) :
    ∃ a b, a ⬝ᵥ d < e ∧ b ⬝ᵥ d < e ∧ a ⊔ b = h := by
  obtain ⟨j, k, hjk, hj, hk⟩ := h₂
  obtain ⟨a, ha, ha', ea⟩ := exists_lower_bound hj h e
  obtain ⟨b, hb, hb', eb⟩ := exists_lower_bound hk h e
  refine ⟨a, b, ha', hb', le_antisymm (sup_le ha hb) fun i ↦ ?_⟩
  by_cases hi : i = j
  · subst i
    exact (eb j hjk).symm.le.trans le_sup_right
  · exact (ea i hi).symm.le.trans le_sup_left

namespace HasExpectedFibers

variable (hf : HasExpectedFibers F d e) (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ n, F i n = ⊤) (hd : 0 ≤ d)
    (h₂ : ∃ j k, j ≠ k ∧ 0 < d j ∧ 0 < d k)

include hf ha hex hd in
/-- The window at a joint bound can be computed as the intersection
of two extended positive windows, even if the joint bound is not positive. -/
theorem inf_baseChange_intersectionStep {a b : ι → ℤ}
    (ha' : a ⬝ᵥ d < e) (hb' : b ⬝ᵥ d < e) (T : Type*) [Ring T] [Algebra R T] :
    (intersectionStep F a).baseChange T ⊓ (intersectionStep F b).baseChange T =
      ⨅ i, (F i ((a ⊔ b) i)).baseChange T := by
  have han : ∀ i, Antitone fun n ↦ (F i n).baseChange T :=
    fun i _ _ hle ↦ baseChange_mono _ (ha i hle)
  rw [hf.baseChange_intersectionStep ha hex hd ha', hf.baseChange_intersectionStep ha hex hd hb',
    intersectionStep_inf han, intersectionStep_def]

include hf ha hex hd in
/-- Vanishing of the joint window of two positive windows is detected
on closed fibres, regardless of the sign of the joint Euler characteristic. -/
theorem vanish_sup {a b : ι → ℤ} (ha' : a ⬝ᵥ d < e) (hb' : b ⬝ᵥ d < e)
    (hv : ∀ p : Ideal R, [p.IsMaximal] →
      (⨅ i, (F i ((a ⊔ b) i)).baseChange p.ResidueField) = ⊥)
    (S : Type*) [Ring S] [Algebra R S] :
    (⨅ i, (F i ((a ⊔ b) i)).baseChange S) = ⊥ := by
  have hc : (a ⊓ b) ⬝ᵥ d < e :=
    lt_of_le_of_lt (dotProduct_le_dotProduct_of_nonneg_right inf_le_left hd) ha'
  have := hf.finite _ ha'
  have := hf.finite _ hb'
  have := hf.projective _ hc
  rw [← hf.inf_baseChange_intersectionStep ha hex hd ha' hb' S]
  refine inf_baseChange_eq_bot_of_residueField
    (antitone_intersectionStep F ha inf_le_left) (antitone_intersectionStep F ha inf_le_right)
    (fun p _ ↦ ⟨hf.injective _ ha' p, hf.injective _ hb' p, by
      rw [hf.inf_baseChange_intersectionStep ha hex hd ha' hb', hv]⟩)
    (hf.injective_lTensor_intersectionStep ha hex hd hc S)

include hf ha hex hd h₂ in
/-- With two positive weights any window vanishing on the closed fibres
vanishes universally, including after nonflat base changes. -/
theorem vanish {h : ι → ℤ} (hv : ∀ p : Ideal R, [p.IsMaximal] →
    (⨅ i, (F i (h i)).baseChange p.ResidueField) = ⊥) (S : Type*) [Ring S] [Algebra R S] :
    (⨅ i, (F i (h i)).baseChange S) = ⊥ := by
  obtain ⟨a, b, ha', hb', rfl⟩ := exists_sup_of_lt h₂ h e
  exact hf.vanish_sup ha hex hd ha' hb' hv S

include hf ha hex hd in
/-- A second positive weight ensures purity at every step of the chosen label. -/
theorem isPure_step {j : ι} (hk : ∃ k, k ≠ j ∧ 0 < d k) (s : ℤ) :
    (F j s).subtype.IsPure := by
  rw [LinearMap.isPure_iff]
  intro A _ _
  exact injective_lTensor_step ha hex (fun _ h ↦
    hf.injective_lTensor_intersectionStep ha hex hd h A) s fun _ h ↦ exists_bounds_le hk h 0 e

include ha hex hd h₂ in
/-- For arbitrary Euler constant, the positive fibre tests and closed-fibre
vanishing at negative Euler characteristic characterize the full window axiom. -/
theorem iff_all_windows :
    (HasExpectedFibers F d e ∧ ∀ h : ι → ℤ, e < h ⬝ᵥ d → ∀ p : Ideal R, [p.IsMaximal] →
      (⨅ i, (F i (h i)).baseChange p.ResidueField) = ⊥) ↔
    ∀ (S : Type u) [CommRing S] [Algebra R S] (h : ι → ℤ),
      WindowCondition S (e - h ⬝ᵥ d) (fun i ↦ F i (h i)) := by
  constructor
  · rintro ⟨H, hv⟩ S _ _ h
    by_cases hh : h ⬝ᵥ d < e
    · exact H.windowCondition ha hex hd hh S
    refine ⟨?_, ?_, ?_, ?_, ?_, fun hn ↦ H.vanish ha hex hd h₂ (hv h (by omega)) S⟩ <;>
      intro hp <;> omega
  · intro H
    exact ⟨(iff_windows ha hex hd).mpr (fun S _ _ h _ ↦ H S h),
      fun h hn p _ ↦ (H p.ResidueField h).vanish (sub_neg.mpr hn)⟩

end HasExpectedFibers

end Filtration

open Filtration

/-- For strictly positive weights at two or more labels, the universal step
conditions reduce to monotonicity, exhaustiveness, the positive fibre criterion
and negative vanishing at closed points. Purity and separatedness follow. -/
theorem universalSteps_iff [Nontrivial ι] (hd : ∀ i, 0 < d i) :
    UniversalSteps.{u} d F ↔ (∀ i, Antitone (F i)) ∧ (∀ i, ⨆ n, F i n = ⊤) ∧
      HasExpectedFibers F d ∧ ∀ h : ι → ℤ, 1 < h ⬝ᵥ d → ∀ p : Ideal R, [p.IsMaximal] →
        (⨅ i, (F i (h i)).baseChange p.ResidueField) = ⊥ := by
  have hn : 0 ≤ d := fun i ↦ (hd i).le
  obtain ⟨j, k, hjk⟩ := exists_pair_ne ι
  have h₂ : ∃ j k, j ≠ k ∧ 0 < d j ∧ 0 < d k := ⟨j, k, hjk, hd j, hd k⟩
  constructor
  · intro H
    exact ⟨H.antitone, H.exhaustive,
      (HasExpectedFibers.iff_all_windows H.antitone H.exhaustive hn h₂).mpr H.windows⟩
  · rintro ⟨ha, hex, hf, hv⟩
    have hw := (HasExpectedFibers.iff_all_windows ha hex hn h₂).mp ⟨hf, hv⟩
    refine ⟨ha, fun i ↦ hf.isPure_step ha hex hn ?_, hex, fun S _ _ i ↦ ?_, hw⟩
    · obtain ⟨l, hl⟩ := exists_ne i
      exact ⟨l, hl, hd l⟩
    · exact iInf_baseChange_eq_bot ha hex (hd i) (e := 1)
        fun h hh ↦ (hw S h).vanish (sub_neg.mpr hh)

end QPainleve.ToricQConnection
