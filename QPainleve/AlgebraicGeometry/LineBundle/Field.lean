/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic

/-! # Invertible modules over a field point -/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- An invertible module on the spectrum of a field is isomorphic to the
tensor unit. No choice of trivialization is fixed. -/
theorem nonempty_iso_unit_of_isInvertible {K : Type u} [Field K]
    (L : (Spec (.of K)).Modules) [SheafOfModules.isInvertible (Spec (.of K)) L] :
    Nonempty (L ≅ 𝟙_ (Spec (.of K)).Modules) := by
  let B : InvertibleSheaf (Spec (.of K)) := ⟨L, inferInstance⟩
  obtain ⟨f⟩ := (InvertibleSheaf.nonempty_iso_trivial_iff_free B).mpr (by infer_instance)
  exact ⟨(SheafOfModules.isInvertible _).ι.mapIso f ≪≫ InvertibleSheaf.trivialObjIsoUnit _⟩

end AlgebraicGeometry.Scheme.Modules
