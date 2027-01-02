/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-! # Pullback of multiplication by a global function on a bundle -/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules

universe u

variable {X : Scheme.{u}}

/-- Pullback carries multiplication by a global function to multiplication
by its pullback. -/
@[simp]
theorem pullback_map_globalSectionsSmul {Y : Scheme.{u}} (p : Y ⟶ X)
    (E : FiniteLocallyFreeSheaf X) (r : Γ(X, ⊤)) :
    (pullback p).map (ObjectProperty.homMk (X := E) (Y := E) (globalSectionsSmul E.obj r)) =
      ObjectProperty.homMk (globalSectionsSmul ((pullback p).obj E).obj (p.appTop r)) := by
  apply ObjectProperty.hom_ext
  rw [pullback_map_hom]
  change eqToHom _ ≫ (Scheme.Modules.pullback p).map (globalSectionsSmul E.obj r) ≫ eqToHom _ =
    globalSectionsSmul _ _
  rw [Scheme.Modules.pullback_map_globalSectionsSmul, globalSectionsSmul_naturality,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Scalar proportionality is unchanged by the canonical identifications
of pulled-back bundles with the pullbacks of their underlying modules. -/
theorem smul_toModuleHom_eq_iff {Y : Scheme.{u}} (p : Y ⟶ X)
    (E F : FiniteLocallyFreeSheaf X) {S : Type*} [Semiring S] [Linear S Y.Modules]
    (c : S) (f g : (pullback p).obj E ⟶ (pullback p).obj F) :
    c • toModuleHom (j := p) (E := E) (F := F) f =
      toModuleHom (j := p) (E := E) (F := F) g ↔
      c • f.hom = g.hom := by
  let a := Linear.homCongr S ((FiniteLocallyFreeSheaf.pullbackCompιIso p).app E)
    ((FiniteLocallyFreeSheaf.pullbackCompιIso p).app F)
  have he (v : (pullback p).obj E ⟶ (pullback p).obj F) :
      toModuleHom (j := p) (E := E) (F := F) v = a v.hom := by
    erw [FiniteLocallyFreeSheaf.toModuleHom_def]
    unfold a
    erw [Linear.homCongr_apply, Category.assoc, Iso.app_inv, Iso.app_hom,
      FiniteLocallyFreeSheaf.pullbackCompιIso_inv_app,
      FiniteLocallyFreeSheaf.pullbackCompιIso_hom_app]
  rw [he, he]
  erw [← a.map_smul, a.injective.eq_iff]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
