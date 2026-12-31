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

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
