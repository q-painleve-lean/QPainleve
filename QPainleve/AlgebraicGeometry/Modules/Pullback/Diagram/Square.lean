/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.AlgebraicGeometry.Modules.Pullback.CommSq

/-! # The scalar comparison on a commutative square of schemes -/

public noncomputable section

open CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S))
    {X Y Z W : C} {p : X ⟶ Y} {q : X ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W}

/-- The two iterated scalar maps agree under the canonical comparison of
pullbacks. No invertibility of the scalar maps is needed. -/
theorem algebraAtMap_commSq (s : CommSq p q f g) :
    (algebraAtMap A p).hom ≫ (pullback (S.map p)).map (algebraAtMap A f).hom ≫
      (pullbackCompIsoOfCommSq (s.map S)).hom.app (algebraAt A W).X =
    (algebraAtMap A q).hom ≫ (pullback (S.map q)).map (algebraAtMap A g).hom := by
  have hp := A.map_comp' f.op.toLoc p.op.toLoc (q ≫ g).op.toLoc
    (congrArg (fun t : X ⟶ W ↦ t.op.toLoc) s.w)
  have hq := A.map_comp' g.op.toLoc q.op.toLoc (q ≫ g).op.toLoc rfl
  unfold overDiagram at hp hq
  erw [Pseudofunctor.comp_mapComp'_eq_mapComp'] at hp hq
  have hp' := hp.symm.trans (congrArg (fun t ↦ (algebraAtMap A (q ≫ g)).hom ≫ t)
    (modulesPseudofunctor_mapComp'_hom_toNatTrans_app (S.map f) (S.map p) (S.map (q ≫ g))
      ((S.map_comp p f).symm.trans (congrArg S.map s.w)) (algebraAt A W).X))
  have hq' := hq.symm.trans (congrArg (fun t ↦ (algebraAtMap A (q ≫ g)).hom ≫ t)
    (modulesPseudofunctor_mapComp'_hom_toNatTrans_app (S.map g) (S.map q) (S.map (q ≫ g))
      (S.map_comp q g).symm (algebraAt A W).X))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun t ↦ t ≫ (pullbackCompIsoOfCommSq (s.map S)).hom.app
    (algebraAt A W).X) hp').trans ?_
  refine Eq.trans ?_ hq'.symm
  exact pullbackCompIsoOfCommSq_compare_paths (s.map S)
    ((S.map_comp p f).symm.trans (congrArg S.map s.w)) (S.map_comp q g).symm
    (algebraAt A W).X (algebraAtMap A (q ≫ g)).hom

end AlgebraicGeometry.Scheme.Modules
