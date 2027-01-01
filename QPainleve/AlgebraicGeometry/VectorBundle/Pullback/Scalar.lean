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

/-- Pulling back a bundle morphism given by a function pulls back that function. -/
theorem pullback_map_hom_eq_globalSectionsSmul {Y : Scheme.{u}} (p : Y ⟶ X)
    {E : FiniteLocallyFreeSheaf X} {f : E ⟶ E} (c : Γ(X, ⊤))
    (h : f.hom = globalSectionsSmul E.obj c) :
    ((FiniteLocallyFreeSheaf.pullback p).map f).hom =
      globalSectionsSmul ((FiniteLocallyFreeSheaf.pullback p).obj E).obj (p.appTop c) := by
  have hf : f = ObjectProperty.homMk (globalSectionsSmul E.obj c) :=
    ObjectProperty.hom_ext _ h
  rw [hf]
  exact congrArg (fun g ↦ g.hom) (pullback_map_globalSectionsSmul p E c)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
