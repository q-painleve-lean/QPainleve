/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.KFlat
import QPainleve.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat

/-! # K-flat resolutions computing all pullbacks -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti.SheafOfModules

universe u

open AlgebraicGeometry

namespace CochainComplex

/-- Each complex admits one K-flat resolution whose termwise inverse image
along every scheme morphism is again K-flat. No boundedness is required. -/
theorem exists_quasiIso_isKFlat_pullback {Y : Scheme.{u}} (K : CochainComplex Y.Modules ℤ) :
    ∃ (P : CochainComplex Y.Modules ℤ) (π : P ⟶ K), QuasiIso π ∧ P.IsKFlat ∧
      ∀ {X : Scheme.{u}} (f : X ⟶ Y),
        IsKFlat (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj P) := by
  have hseq (X : Scheme.{u}) : HasExactColimitsOfShape ℕ X.Modules :=
    inferInstanceAs (HasExactColimitsOfShape ℕ (SheafOfModules.{u} X.ringCatSheaf))
  -- A cellular resolution by flat covers works simultaneously for every pullback.
  let F := SheafOfModules.forget Y.ringCatSheaf
  let a := PresheafOfModules.sheafification.{u} (𝟙 Y.ringCatSheaf.obj)
  let E (M : Y.Modules) : Y.Modules := a.obj (Projective.over (F.obj M))
  let p (M : Y.Modules) : E M ⟶ M :=
    a.map (Projective.π (F.obj M)) ≫ (sheafificationIso _ M).hom
  have (M : Y.Modules) : Epi (p M) :=
    epi_comp' (a.map_epi _) (IsIso.epi_of_iso
      (sheafificationIso _ (show SheafOfModules.{u} Y.ringCatSheaf from M)).hom)
  have h (M : Y.Modules) : PreservesFiniteLimits (tensorLeft (E M)) :=
    PresheafOfModules.preservesFiniteLimits_tensorLeft_sheafification_obj_of_projective
      (R := Y.sheaf) (Projective.over (F.obj M))
  refine ⟨_, kFlatResolution.π E p K, inferInstance, inferInstance, ?_⟩
  intro X f
  have (M : Y.Modules) :
      PreservesFiniteLimits (tensorLeft ((Scheme.Modules.pullback f).obj (E M))) :=
    SheafOfModules.preservesFiniteLimits_tensorLeft_pullback_obj (E M)
      f.toRingCatSheafHom (hM := h M)
  exact (Scheme.Modules.pullback f).isKFlat_map_kFlatResolution E p K

end CochainComplex
