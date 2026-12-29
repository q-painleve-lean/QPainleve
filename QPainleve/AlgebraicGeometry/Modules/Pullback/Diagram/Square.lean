/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram

/-! # The scalar comparison on a commutative square of schemes -/

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S))
    {X Y Z W : C} {p : X ⟶ Y} {q : X ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W}

private theorem algebraAtMap_comp {U : C} (a : X ⟶ U) (b : U ⟶ W) (c : X ⟶ W) (e : a ≫ b = c) :
    (algebraAtMap A a).hom ≫ (pullback (S.map a)).map (algebraAtMap A b).hom =
    (algebraAtMap A c).hom ≫
      (pullbackCongr ((S.map_comp a b).symm.trans (congrArg S.map e))).inv.app
      (algebraAt A W).X ≫ (pullbackComp (S.map a) (S.map b)).inv.app (algebraAt A W).X := by
  subst c
  exact (A.map_comp b.op.toLoc a.op.toLoc).symm.trans (congrArg
    (fun t ↦ (algebraAtMap A (a ≫ b)).hom ≫ t)
    (overDiagram_mapComp_hom_app S a b (algebraAt A W).X))

private theorem compare_paths {X Y Z W : Scheme.{u}} {p : X ⟶ Y} {q : X ⟶ Z}
    {f : Y ⟶ W} {g : Z ⟶ W} {r : X ⟶ W} (s : CommSq p q f g)
    (hp : p ≫ f = r) (hq : q ≫ g = r) (M : W.Modules) {N : X.Modules}
    (a : N ⟶ (pullback r).obj M) :
    (a ≫ (pullbackCongr hp).inv.app M ≫ (pullbackComp p f).inv.app M) ≫
        (pullbackCompIsoOfCommSq s).hom.app M =
      a ≫ (pullbackCongr hq).inv.app M ≫ (pullbackComp q g).inv.app M := by
  rw [pullbackCompIsoOfCommSq_hom_app, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
  simp only [pullbackCongr, eqToIso.inv, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]

/-- The two iterated scalar maps agree under the canonical comparison of
pullbacks. No invertibility of the scalar maps is needed. -/
theorem algebraAtMap_commSq (s : CommSq p q f g) :
    (algebraAtMap A p).hom ≫ (pullback (S.map p)).map (algebraAtMap A f).hom ≫
      (pullbackCompIsoOfCommSq (s.map S)).hom.app (algebraAt A W).X =
    (algebraAtMap A q).hom ≫ (pullback (S.map q)).map (algebraAtMap A g).hom := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun t ↦ t ≫ (pullbackCompIsoOfCommSq (s.map S)).hom.app
    (algebraAt A W).X) (algebraAtMap_comp A p f _ s.w)).trans ?_
  refine Eq.trans ?_ (algebraAtMap_comp A q g _ rfl).symm
  exact compare_paths (s.map S) ((S.map_comp p f).symm.trans (congrArg S.map s.w))
    (S.map_comp q g).symm (algebraAt A W).X (algebraAtMap A (q ≫ g)).hom

end AlgebraicGeometry.Scheme.Modules
