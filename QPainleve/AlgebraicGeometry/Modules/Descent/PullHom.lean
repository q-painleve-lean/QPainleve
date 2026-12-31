/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom

/-! # Transport of maps of pulled-back modules around a commutative square -/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Descent Pseudofunctor

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y U V : Scheme.{u}} {p : Y ⟶ X} {j : U ⟶ X}
    {k : V ⟶ Y} {t : V ⟶ U} {M N : X.Modules}

/-- Restriction of module maps between two pullbacks preserves differences. -/
@[simp] theorem modulesPullHom_sub {M : X.Modules} {N : Y.Modules} {f : U ⟶ X}
    {g : U ⟶ Y} (a b : (pullback f).obj M ⟶ (pullback g).obj N)
    (q : V ⟶ U) (f' : V ⟶ X) (g' : V ⟶ Y) (hf : q ≫ f = f') (hg : q ≫ g = g') :
    modulesPullHom (a - b) q f' g' hf hg =
      modulesPullHom a q f' g' hf hg - modulesPullHom b q f' g' hf hg := by
  simp only [modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom,
    Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub]

/-- In a square, the descent operation on a map of pulled-back modules
is pullback followed by transport through the two comparison isomorphisms. -/
theorem pullHomMapObj_eq_pullbackCompIsoOfCommSq (sq : CommSq t k j p)
    (g : (pullback j).obj M ⟶ (pullback j).obj N) :
    pullHomMapObj (F := modulesPseudofunctor) p g t k k sq.w sq.w =
    (pullbackCompIsoOfCommSq sq).inv.app M ≫
      (pullback t).map g ≫ (pullbackCompIsoOfCommSq sq).hom.app N := by
  have he := pullHomMapObj_def (F := modulesPseudofunctor) p g t k k sq.w sq.w
  rw [modulesPseudofunctor_mapComp'_inv_toNatTrans_app p k _ rfl,
    modulesPseudofunctor_mapComp'_hom_toNatTrans_app p k _ rfl, modulesPseudofunctor_pullHom] at he
  refine he.trans ?_
  simp only [pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id, pullbackCompIsoOfCommSq_inv_app,
    pullbackCompIsoOfCommSq_hom_app, Category.assoc]
  change (pullbackComp k p).hom.app M ≫ ((pullbackCongr sq.w).inv.app M ≫
    (pullbackComp t j).inv.app M ≫ (pullback t).map g ≫ (pullbackComp t j).hom.app N ≫
    (pullbackCongr sq.w).hom.app N) ≫ (pullbackComp k p).inv.app N = _
  simp only [Category.assoc]

end AlgebraicGeometry.Scheme.Modules
