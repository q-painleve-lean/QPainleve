/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidualFactors
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.PointEvaluation
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.MayerVietoris
import TauCeti.Order.Fin.Induction

/-! # Surjectivity of restriction along chains of closed subschemes -/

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

end AlgebraicGeometry.Scheme.IdealSheafData
