/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Pullback comparisons along triangles
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z T : Scheme.{u}} {p : X ⟶ T} {q : Y ⟶ T} {r : Z ⟶ T}

/-- Pullback along a triangle over the identity agrees with the unitor. -/
theorem pullbackTriangle_id {f : X ⟶ X} (hf : f = 𝟙 X) (w : f ≫ p = p) (L : T.Modules) :
    ((pullbackCongr w).inv.app L ≫ (pullbackComp f p).inv.app L) ≫
      (pullbackCongr hf).hom.app ((pullback p).obj L) ≫
        (pullbackId X).hom.app ((pullback p).obj L) = 𝟙 _ := by
  subst f
  simp [pullbackCongr, pseudofunctor_right_unitality_app]

/-- Pullbacks through triangles over a common vertex compose, even when
the composite base arrow is given by a separate morphism. -/
theorem pullbackTriangle_comp {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hk : f ≫ g = k)
    (wf : f ≫ q = p) (wg : g ≫ r = q) (wk : k ≫ r = p) (L : T.Modules) :
    ((pullbackCongr wk).inv.app L ≫ (pullbackComp k r).inv.app L) ≫
      (pullbackCongr hk).inv.app ((pullback r).obj L) ≫
        (pullbackComp f g).inv.app ((pullback r).obj L) =
      ((pullbackCongr wf).inv.app L ≫ (pullbackComp f q).inv.app L) ≫
        (pullback f).map ((pullbackCongr wg).inv.app L ≫ (pullbackComp g r).inv.app L) := by
  subst k p q
  simp only [pullbackCongr_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app, Category.assoc]
  simp [pullbackCongr]

end AlgebraicGeometry.Scheme.Modules
