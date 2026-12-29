/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Homology
import TauCeti.Algebra.Homology.HomologicalComplex.ObjectProperty
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine

/-! # Cohomology of the affine direct image of a quasi-coherent complex -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

variable [IsAffineHom f]

/-- On a termwise quasi-coherent model, termwise pushforward computes the direct image. -/
theorem nonempty_totalDirectImage_Q_obj_iso_of_isQuasicoherent
    (P : CochainComplex X.Modules ℤ) (hP : ∀ i, (P.X i).IsQuasicoherent) :
    Nonempty (f.totalDirectImage.obj (Q.obj P) ≅
      Q.obj (((pushforward f).mapHomologicalComplex _).obj P)) := by
  let F := pushforward f
  have := f.isIso_rightDerivedFunctorUnith_pushforward hP
  exact ⟨f.totalDirectImage.mapIso ((quotientCompQhIso X.Modules).app P).symm ≪≫
    (asIso (F.rightDerivedFunctorUnith.app ((HomotopyCategory.quotient _ _).obj P))).symm ≪≫
    Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).app P) ≪≫
    (quotientCompQhIso Y.Modules).app _⟩

/-- Cohomology comparison given a termwise quasi-coherent representative. -/
theorem nonempty_homology_totalDirectImage_iso_of_model
    (P : CochainComplex X.Modules ℤ) (hP : ∀ i, (P.X i).IsQuasicoherent)
    {K : DerivedCategory X.Modules} (d : Q.obj P ≅ K) (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K) ≅
      (pushforward f).obj ((homologyFunctor X.Modules n).obj K)) := by
  obtain ⟨e⟩ := f.nonempty_totalDirectImage_Q_obj_iso_of_isQuasicoherent P hP
  have : (P.sc n).X₁.IsQuasicoherent := hP _
  have : (P.sc n).X₂.IsQuasicoherent := hP _
  have : (P.sc n).X₃.IsQuasicoherent := hP _
  have : (pushforward f).PreservesLeftHomologyOf (P.sc n) :=
    f.preservesLeftHomologyOf_pushforward_of_isAffineHom (P.sc n)
  exact ⟨(homologyFunctor Y.Modules n).mapIso (f.totalDirectImage.mapIso d.symm ≪≫ e) ≪≫
    (homologyFunctorFactors Y.Modules n).app _ ≪≫ (P.sc n).mapHomologyIso (pushforward f) ≪≫
    (pushforward f).mapIso (((homologyFunctorFactors X.Modules n).app P).symm ≪≫
      (homologyFunctor X.Modules n).mapIso d)⟩

/-- On an affine source, every quasi-coherent complex admits such a model. -/
theorem nonempty_homology_totalDirectImage_iso_of_isAffine [IsAffine X]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj (f.totalDirectImage.obj K) ≅
      (pushforward f).obj ((homologyFunctor X.Modules n).obj K)) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := DQCoh.exists_iso_Q_obj_of_isAffine hK
  exact f.nonempty_homology_totalDirectImage_iso_of_model P hP e n

/-- The cohomology in the original degree of a single quasi-coherent sheaf. -/
theorem nonempty_homology_totalDirectImage_singleFunctor_iso
    (M : X.Modules) [M.IsQuasicoherent] (n : ℤ) :
    Nonempty ((homologyFunctor Y.Modules n).obj
      (f.totalDirectImage.obj ((singleFunctor X.Modules n).obj M)) ≅ (pushforward f).obj M) := by
  let P := (CochainComplex.singleFunctor X.Modules n).obj M
  have hp : ∀ i, (P.X i).IsQuasicoherent :=
    HomologicalComplex.termsIn_iff.mp <|
      (HomologicalComplex.termsIn_single_iff (P := Scheme.Modules.isQuasicoherent X)
        (c := ComplexShape.up ℤ) (n := n) (X := M)).mpr
          (show M.IsQuasicoherent from inferInstance)
  obtain ⟨d⟩ := f.nonempty_homology_totalDirectImage_iso_of_model P hp
    ((singleFunctorIsoCompQ X.Modules n).app M).symm n
  exact ⟨d ≪≫ (pushforward f).mapIso ((singleFunctorCompHomologyFunctorIso X.Modules n).app M)⟩

end AlgebraicGeometry.Scheme.Hom
