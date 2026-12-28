/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

/-! # Base change along a composite direct image -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S X' Y' S' : Scheme.{u}}
    {i : Y ⟶ X} {f : X ⟶ S} {i' : Y' ⟶ X'} {f' : X' ⟶ S'}
    {p : Y' ⟶ Y} {q : X' ⟶ X} {g : S' ⟶ S}

/-- Vertical pasting for the canonical direct image base change map. -/
@[reassoc]
theorem pushforwardBaseChange_vert_comp (u : CommSq p i' i q) (w : CommSq q f' f g)
    (N : Y.Modules) :
    (pullback g).map ((pushforwardComp i f).hom.app N) ≫
      (pushforwardBaseChange (u.vert_comp w)).app N =
    (pushforwardBaseChange w).app ((pushforward i).obj N) ≫
      (pushforward f').map ((pushforwardBaseChange u).app N) ≫
        (pushforwardComp i' f').hom.app ((pullback p).obj N) := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Functor.comp_obj]
  rw [← Category.assoc, (pullbackPushforwardAdjunction g).unit_naturality,
    Category.assoc, unit_comp_pushforward_map_pushforwardBaseChange_app,
    unit_comp_pushforward_map_pushforwardBaseChange_app_assoc]
  have hx := ((pushforwardComp q f).hom ≫ (pushforwardCongr w.w).hom ≫
    (pushforwardComp f' g).inv).naturality_assoc ((pushforwardBaseChange u).app N)
      ((pushforward g).map ((pushforwardComp i' f').hom.app ((pullback p).obj N)))
  dsimp only [Functor.comp_map, Functor.comp_obj] at hx
  rw [← hx, ← (pushforward f).map_comp_assoc,
    unit_comp_pushforward_map_pushforwardBaseChange_app]
  refine hom_ext _ _ fun U ↦ ?_
  simp only [Functor.comp_obj, pushforward_obj_obj, Scheme.Hom.comp_base,
    TopologicalSpace.Opens.map_comp_obj, Functor.map_comp, Category.assoc, Hom.comp_app,
    pushforward_map_app, NatTrans.comp_app, pushforwardComp_hom_app_app,
    pushforwardComp_inv_app_app, pushforwardCongr_hom_app_app, Category.id_comp,
    Category.comp_id, pushforward_obj_presheaf_map]
  rw [← Functor.map_comp]
  congr 2

/-- When base change holds along the first map, base change for the
composite is equivalent to base change along the second on the direct image. -/
theorem isIso_pushforwardBaseChange_app_pushforward_iff
    (u : CommSq p i' i q) (w : CommSq q f' f g) (N : Y.Modules)
    [IsIso ((pushforwardBaseChange u).app N)] :
    IsIso ((pushforwardBaseChange w).app ((pushforward i).obj N)) ↔
      IsIso ((pushforwardBaseChange (u.vert_comp w)).app N) := by
  rw [← isIso_comp_left_iff ((pullback g).map ((pushforwardComp i f).hom.app N))
    ((pushforwardBaseChange (u.vert_comp w)).app N), pushforwardBaseChange_vert_comp u w N,
    isIso_comp_right_iff]

end AlgebraicGeometry.Scheme.Modules
