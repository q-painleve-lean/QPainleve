/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.DualEvaluation
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-! # Pullback of a line functional in a prescribed trivialization of the comparison -/

public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (L : InvertibleSheaf X)
    (N : InvertibleSheaf Y) (i : (pullback p).obj L.obj ≅ N.obj)

/-- The dual comparison induced by an isomorphism identifying a pulled
back line bundle with a prescribed one. -/
def pullbackDualIsoOfIso : (pullback p).obj L.dual.obj ≅ N.dual.obj :=
  (pullback p).mapIso (eqToIso (InvertibleSheaf.dual_obj L)) ≪≫
    @asIso _ _ _ _ (p.pullbackInternalDualComparison L.obj)
      (InvertibleSheaf.isIso_pullbackInternalDualComparison p L) ≪≫
    asIso ((MonoidalClosed.pre i.inv).app (𝟙_ Y.Modules)) ≪≫
    (eqToIso (InvertibleSheaf.dual_obj N)).symm

@[reassoc]
theorem pullbackDualIsoOfIso_hom :
    (p.pullbackDualIsoOfIso L N i).hom =
      (pullback p).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫
        p.pullbackInternalDualComparison L.obj ≫
        (MonoidalClosed.pre i.inv).app (𝟙_ Y.Modules) ≫
        eqToHom (InvertibleSheaf.dual_obj N).symm := by
  erw [pullbackDualIsoOfIso, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    eqToIso.inv, Functor.mapIso_hom, eqToIso.hom, asIso_hom, asIso_hom]

@[reassoc]
theorem pullbackDualIsoOfIso_inv :
    (p.pullbackDualIsoOfIso L N i).inv =
      eqToHom (InvertibleSheaf.dual_obj N) ≫
        (MonoidalClosed.pre i.hom).app (𝟙_ Y.Modules) ≫
        @inv _ _ _ _ (p.pullbackInternalDualComparison L.obj)
          (InvertibleSheaf.isIso_pullbackInternalDualComparison p L) ≫
        (pullback p).map (eqToHom (InvertibleSheaf.dual_obj L).symm) := by
  have := InvertibleSheaf.isIso_pullbackInternalDualComparison p L
  rw [← cancel_epi (p.pullbackDualIsoOfIso L N i).hom, Iso.hom_inv_id,
    pullbackDualIsoOfIso_hom]
  erw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp,
    ← NatTrans.comp_app_assoc, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
    MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp, IsIso.hom_inv_id_assoc,
    ← Functor.map_comp, eqToHom_trans, eqToHom_refl, (pullback p).map_id]

@[reassoc]
theorem pullbackDualIsoOfIso_hom_comp_evaluationEquiv
    (s : Γ(L.obj, ⊤)) (t : Γ(N.obj, ⊤)) (h : i.hom.app ⊤ (p.pullbackSections L.obj ⊤ s) = t) :
    (p.pullbackDualIsoOfIso L N i).hom ≫ eqToHom (InvertibleSheaf.dual_obj N) ≫
        N.evaluationEquiv t =
      (pullback p).map (eqToHom (InvertibleSheaf.dual_obj L) ≫ L.evaluationEquiv s) ≫
        (pullbackObjUnitIso p).hom := by
  erw [pullbackDualIsoOfIso_hom, Category.assoc, Category.assoc, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_comp, Category.assoc,
    InvertibleSheaf.evaluationEquiv_apply, InvertibleSheaf.evaluationEquiv_apply]
  exact congrArg ((pullback p).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫ ·)
    (p.pullbackInternalDualComparison_comp_pre_comp_evaluation L.obj i s t h)

end AlgebraicGeometry.Scheme.Hom
