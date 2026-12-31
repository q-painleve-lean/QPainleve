/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.HigherDirectImage

/-! # Comparing the pushforwards of Čech and injective resolutions -/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {ι : Type u} [Finite ι] (U : ι → X.Opens)
  (f : X ⟶ Y) [IsAffineHom (pullback.diagonal f)]
  (hU : ∀ i, IsAffineHom ((U i).ι ≫ f)) (hcover : ⨆ i, U i = ⊤)
  (M : X.Modules) [M.IsQuasicoherent] (I : InjectiveResolution M)

include hU hcover in
/-- Every map of augmented resolutions from the Čech resolution to an
injective resolution becomes a quasi-isomorphism after pushforward,
provided the cover and diagonal are affine over the base. -/
theorem quasiIso_pushforward_cechSheafComplex_of_comp_eq
    (φ : (cechSheafComplexFunctor U).obj M ⟶ I.cocomplex)
    (hφ : cechSheafComplexAugmentation U M ≫ φ = I.ι) :
    QuasiIso (((pushforward f).mapHomologicalComplex _).map φ) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (((pushforward f).mapHomologicalComplex _ ⋙
    HomologicalComplex.homologyFunctor _ _ q).map φ)
  rw [← (Iso.inv_comp_eq _).mpr
    (higherDirectImageIsoHomologyPushforwardCechSheafComplex_hom_comp_homologyMap
      U f hU hcover M q I φ hφ).symm]
  infer_instance

include hU hcover in
/-- A comparison of the augmented resolutions exists and remains a
quasi-isomorphism on pushing forward. -/
theorem exists_quasiIso_pushforward_cechSheafComplex :
    ∃ φ : (cechSheafComplexFunctor U).obj M ⟶ I.cocomplex,
      cechSheafComplexAugmentation U M ≫ φ = I.ι ∧
        QuasiIso (((pushforward f).mapHomologicalComplex _).map φ) := by
  have := quasiIso_cechSheafComplexAugmentation U M hcover
  let φ := InjectiveResolution.descOfQuasiIso (𝟙 M) I (cechSheafComplexAugmentation U M)
  have hφ : cechSheafComplexAugmentation U M ≫ φ = I.ι := by
    rw [InjectiveResolution.ι_comp_descOfQuasiIso, CategoryTheory.Functor.map_id, Category.id_comp]
  exact ⟨φ, hφ, quasiIso_pushforward_cechSheafComplex_of_comp_eq U f hU hcover M I φ hφ⟩

end AlgebraicGeometry.Scheme.Modules
