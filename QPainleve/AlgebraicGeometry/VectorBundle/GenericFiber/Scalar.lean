/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic
public import QPainleve.AlgebraicGeometry.VectorBundle.Pullback.Scalar

/-! # Global functions on the generic fiber of a bundle -/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules

universe u

variable {X : Scheme.{u}} [IsIntegral X]

/-- Multiplication by a global function commutes with every rational bundle map. -/
@[reassoc]
theorem genericFiber_map_globalSectionsSmul_naturality {E F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ⟶ (genericFiber X).obj F) (r : Γ(X, ⊤)) :
    (genericFiber X).map (ObjectProperty.homMk (X := E) (Y := E) (globalSectionsSmul E.obj r)) ≫ g =
      g ≫ (genericFiber X).map
        (ObjectProperty.homMk (X := F) (Y := F) (globalSectionsSmul F.obj r)) := by
  revert g
  rw [genericFiber_def]
  intro g
  let T := (finiteProjectiveEquiv X.functionField).inverse
  let P := pullback (X.fromSpecStalk (genericPoint X))
  obtain ⟨a, rfl⟩ := T.map_surjective (X := P.obj E) (Y := P.obj F) g
  change T.map _ ≫ T.map a = T.map a ≫ T.map _
  rw [← T.map_comp, ← T.map_comp]
  congr 1
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullback_map_globalSectionsSmul]
  exact globalSectionsSmul_naturality a.hom _

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
