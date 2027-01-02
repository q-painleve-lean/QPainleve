/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Jet.Recovery
import QPainleve.Algebra.Module.Filtration.Intersection.Basic

/-! # Simultaneous approximation at steps raised by a common operator -/

public section

open Module

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {T : End R M} {H : Submodule R M}

/-- A submodule admitting polynomial denominators realizes the simultaneous
jets of the ambient module for any finite family of filtrations raised by
the operator. The target steps need not be independent. -/
theorem HasPolynomialDenominators.iInf_sup_eq_top [Finite ι] (h : H.HasPolynomialDenominators T)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ j, P i j = ⊤)
    (ht : ∀ i j, (P i j).map T ≤ P i (j + 1)) (c : ι → ℤ) :
    (⨅ i, P i (c i)) ⊔ H = ⊤ := by
  let F (k : ℤ) := ⨅ i, P i (c i + k)
  have he : ⨆ k, F k = ⊤ := by
    have hF := iSup_intersectionStep_add_nsmul (b := fun _ ↦ -1) ha (fun _ ↦ by decide) c
    simp only [hex, iInf_top] at hF
    refine top_unique (hF.ge.trans (iSup_le fun n ↦ le_iSup_of_le (-(n : ℤ)) ?_))
    simp [F, intersectionStep_def]
  have hm : Antitone F := by
    intro j k hjk
    simpa only [F, intersectionStep_def] using antitone_intersectionStep P ha
      (show (fun i ↦ c i + j) ≤ (fun i ↦ c i + k) from fun i ↦ add_le_add_right hjk _)
  have hs (k : ℤ) : (F k).map T ≤ F (k + 1) := by
    refine le_iInf fun i ↦ (map_mono (iInf_le _ i)).trans ?_
    rw [← add_assoc]
    exact ht i _
  simpa only [F, add_zero] using h.sup_eq_top hm he hs 0

end Submodule
