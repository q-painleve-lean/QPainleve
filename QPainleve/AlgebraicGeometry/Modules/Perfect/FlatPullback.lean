/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Derived
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Basic

/-! # Flat pullback preserves perfect complexes -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

variable [HasDerivedCategory.{w} Y.Modules] {K : DerivedCategory X.Modules}

/-- Flat pullback carries a local strictly perfect model to a strictly perfect model. -/
theorem isPerfect_mapDerivedCategory_pullback
    (hK : isPerfect X K) (f : Y ⟶ X) [Flat f] :
    isPerfect Y ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) := by
  refine (isPerfect_iff _).mpr fun y ↦ ?_
  obtain ⟨U, hy, P, hP, ⟨e⟩⟩ := (isPerfect_iff K).mp hK (f y)
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  have sq : CommSq (f ⁻¹ᵁ U).ι (f ∣_ U) f U.ι := ⟨by simp⟩
  obtain ⟨a⟩ := sq.nonempty_derivedRestrict_mapDerivedCategory_pullback_iso K
  let F := Scheme.Modules.pullback (f ∣_ U)
  exact ⟨f ⁻¹ᵁ U, hy, _, hP.map_pullback (f ∣_ U), ⟨(F.mapDerivedCategoryFactors.app P).symm ≪≫
    F.mapDerivedCategory.mapIso e ≪≫ a.symm⟩⟩

end AlgebraicGeometry.Scheme.Modules
