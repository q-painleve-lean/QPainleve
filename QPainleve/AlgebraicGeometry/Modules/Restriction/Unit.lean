/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # Recovering a module carried by an open subscheme -/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- If a module vanishes on one member of a two-open cover, the ordinary
direct image of its restriction to the other open recovers it. -/
theorem isIso_restrictAdjunction_unit_app_of_isZero {X : Scheme.{u}}
    {U V : X.Opens} (hUV : U ⊔ V = ⊤) {M : X.Modules} (hM : IsZero (M.restrict U.ι)) :
    IsIso ((restrictAdjunction V.ι).unit.app M) := by
  let A : Bool → X.Opens := fun b ↦ bif b then U else V
  have hc : TopologicalSpace.IsOpenCover A := by
    exact .mk (by simpa [A, iSup_bool_eq] using hUV)
  refine (isIso_iff_of_isOpenCover hc _).2 fun i ↦
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback (A i).ι) _).mp ?_
  cases i
  · exact isIso_restrictFunctor_map_of_isIso_app _ V fun W hW ↦
      isIso_restrictAdjunction_unit_app_app _ _ (by simpa using hW)
  · refine hM.isIso (isZero_restrict_iff ((pushforward V.ι).obj (M.restrict V.ι)) U |>.mpr ?_) _
    intro W hW
    exact (isZero_restrict_iff M U).mp hM _ ((V.ι.image_preimage_le W).trans hW)

end AlgebraicGeometry.Scheme.Modules
