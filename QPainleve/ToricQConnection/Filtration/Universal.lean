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

variable {ι R M : Type*} [Fintype ι] [Semiring R] [AddCommMonoid M] [Module R M]
  {F : ι → ℤ → Submodule R M} {d : ι → ℤ} {j : ι}

/-- Admissible intersections exhaust a step if every tuple with that coordinate
admits a refinement by an admissible tuple. -/
theorem iSup_intersectionStep (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (s : ℤ) {δ : ℤ} (href : ∀ a : ι → ℤ, a j = s → ∃ b : Bounds d j s δ, b.val ≤ a) :
    ⨆ b : Bounds d j s δ, intersectionStep F b.val = F j s := by
  refine le_antisymm (iSup_le fun b ↦ ?_) fun x hx ↦ ?_
  · simpa only [b.property.1] using intersectionStep_le F (h := b.val) j
  · obtain ⟨b, hb⟩ := exists_mem_intersectionStep ha hex href hx
    exact le_iSup (fun b : Bounds d j s δ ↦ intersectionStep F b.val) b hb

/-- A positive weight permits raising one lower bound beyond any prescribed
degree while keeping all other bounds fixed. -/
theorem iInf_eq_bot_of_vanishing (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hj : 0 < d j) {c : ℤ} (hz : ∀ h, c < h ⬝ᵥ d → (⨅ i, F i (h i)) = ⊥) :
    ⨅ n, F j n = ⊥ := by
  classical
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨h, hh⟩ := exists_mem_intersectionStep_of_iSup_eq_top ha hex x
  rw [mem_intersectionStep] at hh
  obtain ⟨n, hn⟩ := exists_lt_nsmul hj (c - h ⬝ᵥ d)
  rw [nsmul_eq_mul] at hn
  have hn : c < (h + Pi.single j (n : ℤ)) ⬝ᵥ d := by
    rw [add_dotProduct, single_dotProduct]
    omega
  rw [← hz _ hn, mem_iInf]
  rw [← and_forall_ne j]
  exact ⟨(mem_iInf _).mp hx _, fun i e ↦ by simpa [e] using hh i⟩

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {F : ι → ℤ → Submodule R M}

/-- Tensor injectivity on the positive intersections suffices for tensor
injectivity on the whole step. Only the step itself needs an admissible tuple. -/
theorem injective_lTensor_step (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hd : 0 ≤ d)
    {A : Type*} [AddCommMonoid A] [Module R A]
    (hi : ∀ h, h ⬝ᵥ d < 1 → Function.Injective ((intersectionStep F h).subtype.lTensor A))
    (s : ℤ) (hb : ∃ h : ι → ℤ, h j = s ∧ h ⬝ᵥ d < 1) :
    Function.Injective ((F j s).subtype.lTensor A) := by
  obtain ⟨h, hj, hh⟩ := hb
  have hb : Nonempty (Bounds d j s 0) := ⟨⟨h, hj, by simpa only [add_zero] using hh⟩⟩
  refine injective_lTensor_subtype_of_directed ?_ ?_ (iSup_intersectionStep ha hex s
    (fun _ ↦ exists_bounds_le_of_nonempty hd hb))
  · exact (directed_bounds hd).mono_comp (· ≥ ·) (g := intersectionStep F)
      (fun _ _ h ↦ antitone_intersectionStep F ha h)
  · exact fun a ↦ hi _ (by simpa only [add_zero] using a.property.2)

/-- After changing the base, vanishing of the recomputed intersections of
negative expected rank forces separatedness of each positive-weight filtration. -/
theorem iInf_baseChange_eq_bot (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hj : 0 < d j) {S : Type*} [Semiring S] [Algebra R S]
    (hz : ∀ h, 1 < h ⬝ᵥ d → (⨅ i, (F i (h i)).baseChange S) = ⊥) :
    ⨅ n, (F j n).baseChange S = ⊥ := by
  refine iInf_eq_bot_of_vanishing (F := fun i n ↦ (F i n).baseChange S)
    (fun i _ _ h ↦ baseChange_mono _ (ha i h)) (fun i ↦ ?_) hj (c := 1) hz
  rw [← baseChange_iSup, hex, baseChange_top]

end QPainleve.ToricQConnection.Filtration
