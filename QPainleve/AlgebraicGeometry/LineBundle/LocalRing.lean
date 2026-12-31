/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import Mathlib.RingTheory.LocalRing.Module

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
  obtain ⟨hfin, hproj⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ
    ((InvertibleSheaf.toFiniteLocallyFree (Spec R)).obj B)
  have : Module.Finite R (moduleSpecΓFunctor.obj B.obj) := hfin
  have : Module.Projective R (moduleSpecΓFunctor.obj B.obj) := hproj
  obtain ⟨f⟩ := (InvertibleSheaf.nonempty_iso_trivial_iff_free B).mpr
    Module.free_of_flat_of_isLocalRing
  exact ⟨(SheafOfModules.isInvertible _).ι.mapIso f ≪≫ InvertibleSheaf.trivialObjIsoUnit _⟩

end AlgebraicGeometry.Scheme.Modules
