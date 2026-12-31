/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.KFlat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.KFlat

/-! # K-flat resolutions computing all pullbacks -/

public section

open CategoryTheory CategoryTheory.Limits

universe u

open AlgebraicGeometry

namespace CochainComplex

/-- Each complex admits one K-flat resolution whose termwise inverse image
along every scheme morphism is again K-flat. No boundedness is required. -/
theorem exists_quasiIso_isKFlat_pullback {Y : Scheme.{u}} (K : CochainComplex Y.Modules ℤ) :
    ∃ (P : CochainComplex Y.Modules ℤ) (π : P ⟶ K), QuasiIso π ∧ P.IsKFlat ∧
      ∀ {X : Scheme.{u}} (f : X ⟶ Y),
        IsKFlat (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj P) :=
  let L : CochainComplex (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) ℤ := K
  ⟨_, kFlatResolution.π _ SheafOfModules.freeYonedaCoverπ L,
    kFlatResolution.quasiIso_π _ SheafOfModules.freeYonedaCoverπ L,
    isKFlat_kFlatResolution _ _ L, fun {_} f ↦
      (SheafOfModules.pullback f.toRingCatSheafHom).isKFlat_map_kFlatResolution _ _ L⟩

end CochainComplex
