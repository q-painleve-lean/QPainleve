/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Grade
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import QPainleve.LinearAlgebra.TensorProduct.Directed

/-!
# Universal properties of individual filtration steps

Positive intersections exhaust a fixed step. Their tensor injectivity
therefore suffices for that step. Negative intersections control the
opposite limit by raising just the chosen bound.
-/

public section

open Submodule

namespace QPainleve.ToricQConnection.Filtration

variable {ι R M : Type*} [Fintype ι] [Ring R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {d : ι → ℤ} {j : ι}

/-- Lowering all the other bounds computes an individual step. -/
theorem iSup_intersectionStep (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hk : ∃ k, k ≠ j ∧ 0 < d k) (s : ℤ) :
    ⨆ b : Bounds d j s, intersectionStep F b.val = F j s := by
  refine le_antisymm (iSup_le fun b ↦ ?_) fun x hx ↦ ?_
  · simpa only [b.property.1] using intersectionStep_le F (h := b.val) j
  · obtain ⟨b, hb⟩ := exists_mem_intersectionStep ha hex hk hx
    exact le_iSup (fun b : Bounds d j s ↦ intersectionStep F b.val) b hb

/-- A positive weight permits raising one lower bound beyond any prescribed
degree while keeping all other bounds fixed. -/
theorem iInf_eq_bot_of_vanishing (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hj : 0 < d j) {c : ℤ} (hz : ∀ h, c < h ⬝ᵥ d → (⨅ i, F i (h i)) = ⊥) :
    ⨅ n, F j n = ⊥ := by
  classical
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨h, hh⟩ := exists_mem_intersectionStep_of_iSup_eq_top ha hex x
  rw [mem_intersectionStep] at hh
  let n := max 0 (c + 1 - h ⬝ᵥ d)
  have hn : c < (h + Pi.single j n) ⬝ᵥ d := by
    rw [add_dotProduct, single_dotProduct]
    have := (le_max_right 0 (c + 1 - h ⬝ᵥ d)).trans
      (le_mul_of_one_le_right (le_max_left _ _) (show 1 ≤ d j by omega))
    unfold n
    omega
  rw [← hz _ hn, mem_iInf]
  intro i
  by_cases e : i = j
  · subst i
    exact (mem_iInf _).mp hx _
  · simpa [e] using hh i

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M}

/-- Tensor injectivity on the positive intersections suffices for tensor
injectivity on the whole step, even for a nonflat coefficient module. -/
theorem injective_lTensor_step (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hd : 0 ≤ d) (hk : ∃ k, k ≠ j ∧ 0 < d k)
    {A : Type*} [AddCommMonoid A] [Module R A]
    (hi : ∀ h, h ⬝ᵥ d < 1 → Function.Injective ((intersectionStep F h).subtype.lTensor A))
    (s : ℤ) : Function.Injective ((F j s).subtype.lTensor A) := by
  obtain ⟨b, _⟩ := exists_bounds_le hk (h := fun _ ↦ s) rfl
  have : Nonempty (Bounds d j s) := ⟨b⟩
  refine injective_lTensor_subtype_of_directed ?_ ?_ (iSup_intersectionStep ha hex hk s)
  · exact (directed_bounds hd).mono_comp (· ≥ ·) (g := intersectionStep F)
      (fun _ _ h ↦ antitone_intersectionStep F ha h)
  · intro a
    exact hi _ (lt_of_le_of_lt (le_add_of_nonneg_right (hd j)) a.property.2)

/-- After changing the base, vanishing of the recomputed intersections of
negative expected rank forces separatedness of each positive-weight filtration. -/
theorem iInf_baseChange_eq_bot (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hj : 0 < d j) {S : Type*} [Ring S] [Algebra R S]
    (hz : ∀ h, 1 < h ⬝ᵥ d → (⨅ i, (F i (h i)).baseChange S) = ⊥) :
    ⨅ n, (F j n).baseChange S = ⊥ := by
  refine iInf_eq_bot_of_vanishing (F := fun i n ↦ (F i n).baseChange S)
    (fun i _ _ h ↦ baseChange_mono _ (ha i h)) (fun i ↦ ?_) hj (c := 1) hz
  rw [← baseChange_iSup, hex, baseChange_top]

end QPainleve.ToricQConnection.Filtration
