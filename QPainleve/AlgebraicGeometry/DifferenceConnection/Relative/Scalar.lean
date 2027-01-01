/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.BaseAction

/-! # Scalars of relative difference connections over an affine base -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : Type u} [CommRing S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]

open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {σ : X ⟶ X} [σ.IsOver (Spec (.of R))] {I : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I)

/-- A base scalar acts on a connection over an affine scheme. -/
def scalarHom (c : R) : E ⟶ E :=
  (baseAction E (X ↘ Spec (.of R)) HomIsOver.comp_over
    ((Scheme.ΓSpecIso (.of R)).inv c)).asHom

/-- Its underlying morphism is the corresponding multiple of the identity. -/
@[simp] theorem scalarHom_hom (c : R) :
    (scalarHom E c).hom.hom.hom = c • 𝟙 E.sheaf.obj := by
  rw [scalarHom, baseAction_apply, smul_eq_comp_globalSectionsSmul, Category.id_comp,
    baseRingToGlobalSections_apply]

/-- The action of the units of the base ring on a relative difference connection. -/
def scalarAut : Rˣ →* Aut E :=
  (baseAut E (X ↘ Spec (.of R)) HomIsOver.comp_over).comp
    (Units.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom)

/-- The morphism of the automorphism induced by a unit is its scalar action. -/
@[simp] theorem scalarAut_hom (c : Rˣ) : (scalarAut E c).asIso.hom = scalarHom E (c : R) := by
  apply hom_ext
  apply ObjectProperty.hom_ext
  rw [scalarHom_hom, smul_eq_comp_globalSectionsSmul, Category.id_comp,
    baseRingToGlobalSections_apply, scalarAut, MonoidHom.comp_apply, baseAut_apply]
  rfl

/-- Every horizontal morphism commutes with the action of the base ring. -/
@[reassoc] theorem scalarHom_naturality {F : RelativeDifferenceConnection σ I} (f : E ⟶ F) (c : R) :
    scalarHom E c ≫ f = f ≫ scalarHom F c :=
  baseAction_naturality E (X ↘ Spec (.of R)) HomIsOver.comp_over f
    ((Scheme.ΓSpecIso (.of R)).inv c)

/-- Pullback takes a scalar endomorphism to the endomorphism of the image scalar. -/
theorem map_scalarHom {τ : Y ⟶ Y} [τ.IsOver (Spec (.of S))]
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (φ : R →+* S)
    (hp : p ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom φ))
    (c : R) :
    (pullback p e I).map (scalarHom E c) = scalarHom ((pullback p e I).obj E) (φ c) := by
  apply hom_ext
  rw [pullback_map_hom]
  apply ObjectProperty.hom_ext
  rw [scalarHom_hom]
  have h := scalarHom_hom E c
  rw [Scheme.Modules.smul_eq_comp_globalSectionsSmul, Category.id_comp] at h
  rw [FiniteLocallyFreeSheaf.pullback_map_hom_eq_globalSectionsSmul p _ h,
    Scheme.Hom.appTop_baseRingToGlobalSections_of_comp_eq hp,
    Scheme.Modules.smul_eq_comp_globalSectionsSmul, Category.id_comp]
  rfl

/-- Pullback transports the action through the homomorphism on units. -/
theorem mapAut_scalarAut {τ : Y ⟶ Y} [τ.IsOver (Spec (.of S))]
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (φ : R →+* S)
    (hp : p ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom φ))
    (c : Rˣ) :
    (pullback p e I).mapAut E (scalarAut E c) =
      scalarAut ((pullback p e I).obj E) (c.map φ.toMonoidHom) := by
  apply Aut.ext
  apply Iso.ext
  change (pullback p e I).map (scalarAut E c).asIso.hom = _
  rw [scalarAut_hom, scalarAut_hom]
  exact map_scalarHom E p e φ hp c

/-- The canonical map on units is bijective precisely when each
automorphism acts on the bundle as a unique unit. -/
theorem bijective_scalarAut_iff :
    Function.Bijective (scalarAut E : Rˣ →* Aut E) ↔
      ∀ a : E ≅ E, ∃! c : Rˣ, (c : R) • 𝟙 E.sheaf.obj = a.hom.hom.hom.hom := by
  have he (c : Rˣ) (a : Aut E) : scalarAut E c = a ↔
      (c : R) • 𝟙 E.sheaf.obj = a.asIso.hom.hom.hom.hom := by
    constructor
    · rintro rfl
      rw [scalarAut_hom, scalarHom_hom]
    · intro h
      apply Aut.ext
      apply Iso.ext
      apply hom_ext
      apply ObjectProperty.hom_ext
      rw [scalarAut_hom, scalarHom_hom, h]
  rw [Function.bijective_iff_existsUnique]
  exact ⟨fun h a ↦ (existsUnique_congr (fun c ↦ he c (.of a))).mp (h (.of a)),
    fun h a ↦ (existsUnique_congr (fun c ↦ he c a)).mpr (h a.asIso)⟩

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
