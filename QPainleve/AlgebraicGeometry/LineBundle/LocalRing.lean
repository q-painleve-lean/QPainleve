/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! # Invertible modules over a local ring -/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- An invertible module on the spectrum of a local ring is isomorphic to the
tensor unit. No choice of trivialization is fixed. -/
theorem nonempty_iso_unit_of_isInvertible {R : CommRingCat.{u}} [IsLocalRing R]
    (L : (Spec R).Modules) [SheafOfModules.isInvertible (Spec R) L] :
    Nonempty (L ≅ 𝟙_ (Spec R).Modules) := by
  let B : InvertibleSheaf (Spec R) := ⟨L, inferInstance⟩
  have : Subsingleton (LineBundleClass (Spec R)) :=
    LineBundleClass.subsingleton_spec_of_isLocalRing R
  exact LineBundleClass.mk_eq_one_iff.mp (Subsingleton.elim (LineBundleClass.mk B) 1)

end AlgebraicGeometry.Scheme.Modules
