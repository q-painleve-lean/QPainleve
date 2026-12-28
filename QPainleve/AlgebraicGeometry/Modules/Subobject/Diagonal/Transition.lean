/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Transition
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Flat
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Exact.Bicartesian

/-! # Universal comparison of interval computations

Only the added interval needs to be flat. In particular, neither
the initial target nor the ambient principal parts need be flat.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Subobject hiding pullback
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} (g : T ⟶ Y)

variable {I : Type*} [Finite I] {U V W : I → Subobject M} (h : U ≤ V) (k : V ≤ W)

/-- Even a nonflat pullback preserves the cartesian and cocartesian
comparison when the added pieces are flat. This statement concerns the
maps of the original sheaves and requires no exhaustiveness assumption. -/
theorem bicartesianSq_map_intervalRestriction [Epi (intervalRestriction k)]
    (hg : ∀ i, IsFlatOver (cokernel (ofLE _ _ (k i))) (𝟙 Y)) :
    BicartesianSq ((pullback g).map (ofLE _ _ (iInf_mono k)))
      ((pullback g).map (intervalRestriction h))
      ((pullback g).map (intervalRestriction (h.trans k)))
      ((pullback g).map (intervalProductMap h (h.trans k) le_rfl k)) := by
  apply (TauCeti.ExactStructure.abelian _).bicartesianSq_of_isPushout_of_isInflation
  · rw [TauCeti.ExactStructure.abelian_isInflation_iff]
    exact mono_pullback_ofLE_iInf_of_epi k hg g
  · exact (pullback g).map_isPushout (bicartesianSq_intervalRestriction h k).toIsPushout

end AlgebraicGeometry.Scheme.Modules
