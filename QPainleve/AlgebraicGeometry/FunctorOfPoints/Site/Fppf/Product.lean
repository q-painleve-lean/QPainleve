/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
public import QPainleve.Algebra.Category.CommAlgCat.FiniteProducts
import QPainleve.RingTheory.Localization.Pi

/-! # Finite product covers on the affine fppf site

The projections are principal localizations and jointly detect equality
of sections of separated presheaves.
-/

public section

open CategoryTheory Opposite

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}

variable {ι : Type*} {B : ι → CommAlgCat.{u} R}

variable [_root_.Finite ι] {C : CommAlgCat.{u} R} (π : ∀ i, C ⟶ B i)
    (hπ : Function.Bijective (RingHom.pi fun i ↦ (π i).hom.toRingHom))

include hπ in
/-- The coordinate projections of a finite product form an fppf cover,
including the empty product. -/
theorem ofArrows_mem_fppfPrecoverageAlgebraic_of_bijective :
    Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (π i).op) ∈
      fppfPrecoverageAlgebraic R (op C) :=
  (ofArrows_mem_fppfPrecoverageAlgebraic_iff _).mpr
    ⟨.of_bijective hπ, fun i ↦
      (Pi.finitePresentation_evalRingHom (B := fun j ↦ B j) i).comp (.of_bijective hπ)⟩

/-- Separatedness suffices to detect equality on finite product projections. -/
theorem injectivePiMap_of_isSeparated_fppfTopologyAlgebraic
    (hF : Presieve.IsSeparated (fppfTopologyAlgebraic R) F) : InjectivePiMap F := by
  rw [injectivePiMap_iff]
  intro n B C π hπ x y h
  rw [fppfTopologyAlgebraic_def] at hF
  have hs := hF _ (Precoverage.generate_mem_toGrothendieck
    (ofArrows_mem_fppfPrecoverageAlgebraic_of_bijective π hπ))
  rw [← Presieve.isSeparatedFor_iff_generate] at hs
  apply hs.ext
  rintro _ _ ⟨i⟩
  exact congrFun h i

end TauCeti.CommAlgCat
