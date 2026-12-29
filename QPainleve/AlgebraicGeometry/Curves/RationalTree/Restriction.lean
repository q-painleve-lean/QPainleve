/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Residual
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.MayerVietoris
import TauCeti.Order.Fin.Induction

/-! # Restriction to tails of a chain with nonnegative degrees -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

open CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {m : ℕ} {E : Fin (m + 1) → X.IdealSheafData}
    {k : Type u} [Field k] [X.Over (Spec (.of k))]
    {L : InvertibleSheaf X}

variable {i j : Fin (m + 1)} (hij : i ≤ j)
    (hu : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j →
      E l.castSucc = residualFactors E l.castSucc ⊓ E l.succ)

include hu hij in
/-- Gluing on the discarded interval gives the endpoint inclusion. -/
theorem le_of_eq_residualFactors_inf_succ : E i ≤ E j := by
  induction i, j, hij using Fin.le_induction_castSucc with
  | refl => exact le_rfl
  | succ i l hle ih =>
    exact (ih (fun a ha hb ↦ hu a ha (hb.trans l.castSucc_lt_succ))).trans
      ((hu l hle l.castSucc_lt_succ).le.trans inf_le_right)

section

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    {M : X.Modules} [PreservesFiniteLimits (tensorLeft M)]

local notation "res " h:arg => tensorRestrictionMap R M h

/-- Extending from a tail only requires extension from each overlap to
the discarded component, with no rationality or positivity assumptions. -/
theorem surjective_tensorRestrictionMap_of_residualFactors
    (hs : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j →
      Function.Surjective (res (le_sup_left :
        residualFactors E l.castSucc ≤ residualFactors E l.castSucc ⊔ E l.succ))) :
    Function.Surjective (res (le_of_eq_residualFactors_inf_succ hij hu)) := by
  induction i, j, hij using Fin.le_induction_castSucc with
  | refl => rw [tensorRestrictionMap_refl]; exact Function.surjective_id
  | succ i l hle ih =>
    have hlt := l.castSucc_lt_succ
    have hu' := fun a ha (hb : Fin.castSucc a < l.castSucc) ↦ hu a ha (hb.trans hlt)
    have h₁ := ih hu' (fun a ha hb ↦ hs a ha (hb.trans hlt))
    have h₂ : E l.castSucc ≤ E l.succ := (hu l hle hlt).le.trans inf_le_right
    rw [← tensorRestrictionMap_comp R M (le_of_eq_residualFactors_inf_succ hle hu') h₂]
    apply Function.Surjective.comp _ h₁
    suffices ∀ I : X.IdealSheafData, I = residualFactors E l.castSucc ⊓ E l.succ →
        ∀ h : I ≤ E l.succ, Function.Surjective (res h) from this _ (hu l hle hlt) _
    rintro _ rfl _
    exact surjective_tensorRestrictionMap_inf_le_right (hs l hle hlt)

end

local notation "res " h:arg => tensorRestrictionMap k L.obj h

/-- At rational gluing points, generation on the discarded components
suffices to extend all sections from the retained tail. -/
theorem surjective_tensorRestrictionMap_of_isGloballyGenerated_residualFactors
    (hp : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j →
      IsIso ((residualFactors E l.castSucc ⊔ E l.succ).subscheme ↘ Spec (.of k)))
    (hg : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j →
      ((InvertibleSheaf.pullback (residualFactors E l.castSucc).subschemeι).obj
        L).IsGloballyGenerated) :
    Function.Surjective (res (le_of_eq_residualFactors_inf_succ hij hu)) := by
  have : PreservesLimits (tensorLeft L.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
  apply surjective_tensorRestrictionMap_of_residualFactors hij hu
  intro l hl hl'
  have := hp l hl hl'
  exact surjective_tensorRestrictionMap_of_isGloballyGenerated le_sup_left (hg l hl hl')

variable (hp : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j →
      IsIso ((residualFactors E l.castSucc ⊔ E l.succ).subscheme ↘ Spec (.of k)))
    {d : Fin (m + 1) → ℕ}
    (ha : ∀ l ∈ Finset.Ico i j, HasNonnegativeTreeDegree k L (residualFactors E l) (d l))

include hp ha

private theorem surjective_of_treeDegree :
    Function.Surjective (res (le_of_eq_residualFactors_inf_succ hij hu)) :=
  surjective_tensorRestrictionMap_of_isGloballyGenerated_residualFactors hij hu hp
    (fun _ hl hl' ↦ (ha _ (Finset.mem_Ico.mpr ⟨hl, hl'⟩)).isGloballyGenerated)

omit hp ha in
private theorem ker_step {A B C : X.IdealSheafData} {r : ℕ}
    (he : A = B ⊓ C) (h : HasNonnegativeTreeDegree k L B r)
    [IsIso ((B ⊔ C).subscheme ↘ Spec (.of k))] (hle : A ≤ C) :
    Module.Finite k (LinearMap.ker (res hle)) ∧ Module.finrank k (LinearMap.ker (res hle)) = r := by
  subst A
  have : PreservesLimits (tensorLeft L.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
  obtain ⟨e⟩ := nonempty_ker_tensorRestrictionMap_inf_le_right_equiv
    (k := k) (E := L.obj) (I := B) (J := C)
  have := Module.finite_of_finrank_eq_succ h.finrank_cohomology_zero
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (h.finrank_ker_tensorRestrictionMap _)⟩

/-- The restriction kernel is finite even if the retained tail has infinitely
many sections. Its dimension is the sum of the discarded degrees. -/
theorem finite_and_finrank_ker_tensorRestrictionMap_of_residualFactors :
    Module.Finite k (LinearMap.ker (res (le_of_eq_residualFactors_inf_succ hij hu))) ∧
    Module.finrank k (LinearMap.ker (res (le_of_eq_residualFactors_inf_succ hij hu))) =
      ∑ l ∈ Finset.Ico i j, d l := by
  induction i, j, hij using Fin.le_induction_castSucc with
  | refl =>
    rw [tensorRestrictionMap_refl, LinearMap.ker_id]
    exact ⟨inferInstance, by simp⟩
  | succ i l hle ih =>
    have hlt := l.castSucc_lt_succ
    have hu' := fun a ha (hb : Fin.castSucc a < l.castSucc) ↦ hu a ha (hb.trans hlt)
    have hp' := fun a ha (hb : Fin.castSucc a < l.castSucc) ↦ hp a ha (hb.trans hlt)
    have ha' := fun a (h : a ∈ Finset.Ico i l.castSucc) ↦
      ha a (Finset.Ico_subset_Ico_right hlt.le h)
    obtain ⟨hf, hr⟩ := ih hu' hp' ha'
    have hs := surjective_of_treeDegree hle hu' hp' ha'
    have := hp l hle hlt
    have h₂ : E l.castSucc ≤ E l.succ := (hu l hle hlt).le.trans inf_le_right
    obtain ⟨hf', hr'⟩ := ker_step (hu l hle hlt) (ha _ (Finset.mem_Ico.mpr ⟨hle, hlt⟩)) h₂
    let f := res (le_of_eq_residualFactors_inf_succ hle hu')
    let g := res h₂
    have : Module.Finite k (LinearMap.ker (g ∘ₗ f)) :=
      Module.Finite.of_exact (f.exact_inclusion_kerCompToKer g) (f.surjective_kerCompToKer g hs)
    have he : Finset.Ico i l.succ = insert l.castSucc (Finset.Ico i l.castSucc) := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_Ico]
      have : l.succ.val = l.castSucc.val + 1 := rfl
      omega
    rw [← tensorRestrictionMap_comp k L.obj (le_of_eq_residualFactors_inf_succ hle hu') h₂]
    refine ⟨this, ?_⟩
    rw [LinearMap.finrank_ker_comp_of_surjective _ hs, hr, hr', he, Finset.sum_insert (by simp),
      add_comm]

/-- Sections extend uniquely exactly when all discarded degrees vanish. -/
theorem bijective_tensorRestrictionMap_of_residualFactors_iff :
    Function.Bijective (res (le_of_eq_residualFactors_inf_succ hij hu)) ↔
      ∀ l ∈ Finset.Ico i j, d l = 0 := by
  obtain ⟨hf, hr⟩ := finite_and_finrank_ker_tensorRestrictionMap_of_residualFactors hij hu hp ha
  rw [Function.Bijective, and_iff_left (surjective_of_treeDegree hij hu hp ha),
    ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, hr,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]

end AlgebraicGeometry.Scheme.IdealSheafData
