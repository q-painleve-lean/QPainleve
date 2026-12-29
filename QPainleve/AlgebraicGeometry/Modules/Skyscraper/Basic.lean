/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Skyscraper
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType

/-! # Quasi-coherence and finite type of residue field skyscrapers -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (x : X)

/-- The residue field skyscraper is the direct image of the unit on the spectrum of
the residue field. -/
theorem nonempty_pushforward_unit_iso_skyscraperResidueField :
    Nonempty ((Modules.pushforward (X.fromSpecResidueField x)).obj
      (Modules.unit (Spec (X.residueField x))) ≅ skyscraperResidueField x) := by
  have h := Hom.nonempty_pushforward_unit_iso_skyscraperResidueField_of_subsingleton
    (X.fromSpecResidueField x) (default : Spec (X.residueField x))
  rwa [fromSpecResidueField_apply] at h

/-- The residue field skyscraper is quasi-coherent at an arbitrary point. -/
instance isQuasicoherent_skyscraperResidueField :
    (skyscraperResidueField x).IsQuasicoherent := by
  obtain ⟨i⟩ := nonempty_pushforward_unit_iso_skyscraperResidueField x
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso i
    (Modules.isQuasicoherent_pushforward _ _)

variable {x} in
/-- At a closed point the residue field skyscraper is of finite type. -/
theorem isFiniteType_skyscraperResidueField (hx : IsClosed ({x} : Set X)) :
    (skyscraperResidueField x).IsFiniteType := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  obtain ⟨i⟩ := nonempty_pushforward_unit_iso_skyscraperResidueField x
  exact SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf) i

end AlgebraicGeometry.Scheme
