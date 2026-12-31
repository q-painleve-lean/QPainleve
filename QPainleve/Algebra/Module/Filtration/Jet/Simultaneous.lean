/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Jet.Recovery
import TauCeti.Algebra.Module.Submodule.Map
import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.Algebra.Module.Submodule.Directed.Basic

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

/-- For filtrations pulled back along an intertwining map, simultaneous jets
can be represented in any submodule of the source admitting polynomial denominators. -/
theorem HasPolynomialDenominators.iInf_sup_eq_top_comap [Finite ι]
    {N : Type*} [AddCommGroup N] [Module R N] {g : N →ₗ[R] M} {D : End R N}
    {K : Submodule R N} (hK : K.HasPolynomialDenominators D)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ j, P i j = ⊤)
    (ht : ∀ i j, (P i j).map T ≤ P i (j + 1)) (c : ι → ℤ)
    (he : T ∘ₗ g = g ∘ₗ D) :
    (⨅ i, (P i (c i)).comap g) ⊔ K = ⊤ := by
  refine hK.iInf_sup_eq_top (P := fun i j ↦ (P i j).comap g)
    (fun i _ _ hij ↦ comap_mono (ha i hij)) (fun i ↦ ?_) (fun i j ↦ ?_) c
  · rw [← comap_iSup_of_directed _ (ha i).directed_le, hex, comap_top]
  · exact map_comap_le_comap_of_intertwine (map_le_iff_le_comap.mp (ht i j))
      (fun x ↦ DFunLike.congr_fun he x)

end Submodule
