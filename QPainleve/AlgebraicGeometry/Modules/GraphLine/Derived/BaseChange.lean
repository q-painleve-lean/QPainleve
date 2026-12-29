/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Pullback
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Equivalence

/-! # Naturality of reconstruction under flat base change -/

public noncomputable section

open TauCeti.AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

namespace CategoryTheory.IsPullback

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [Flat p] (H : IsPullback p q f g) (n : ℤ)
    [IsSeparated f] [IsSeparated q]

/-- Pulling back the reconstructed section and line gives the pair
reconstructed after pullback. This is the ordinary comparison followed
by the inverse cohomology comparison. -/
def derivedGraphLineInverseIso :
    (f.derivedGraphLineEquiv n).inverse ⋙ H.sectionLinePullback ≅
      H.derivedGraphLinePullback n ⋙ (q.derivedGraphLineEquiv n).inverse :=
  eqToIso (congrArg (· ⋙ H.sectionLinePullback) (f.derivedGraphLineEquiv_inverse n)) ≪≫
    Functor.isoWhiskerLeft (f.graphLineProperty.singleCoreEquiv n).functor H.graphLineInverseIso ≪≫
    Functor.isoWhiskerRight (H.derivedGraphLinePullbackHomologyIso n).symm
      q.graphLineEquiv.inverse ≪≫
    eqToIso (congrArg (H.derivedGraphLinePullback n ⋙ ·) (q.derivedGraphLineEquiv_inverse n).symm)

variable (K : (f.graphLineProperty.singleCore n).FullSubcategory)

@[simp] theorem derivedGraphLineInverseIso_hom_app :
    (H.derivedGraphLineInverseIso n).hom.app K =
      eqToHom (by rw [Scheme.Hom.derivedGraphLineEquiv_inverse]; rfl) ≫
      H.graphLineInverseIso.hom.app ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) ≫
      q.graphLineEquiv.inverse.map
          ((H.derivedGraphLinePullbackHomologyIso n).inv.app K) ≫
      eqToHom (by rw [Scheme.Hom.derivedGraphLineEquiv_inverse]; rfl) := by
  simp only [derivedGraphLineInverseIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, CategoryTheory.eqToHom_app]
  rfl

@[simp] theorem derivedGraphLineInverseIso_inv_app :
    (H.derivedGraphLineInverseIso n).inv.app K =
      eqToHom (by rw [Scheme.Hom.derivedGraphLineEquiv_inverse]; rfl) ≫
      q.graphLineEquiv.inverse.map ((H.derivedGraphLinePullbackHomologyIso n).hom.app K) ≫
      H.graphLineInverseIso.inv.app ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) ≫
      eqToHom (by rw [Scheme.Hom.derivedGraphLineEquiv_inverse]; rfl) := by
  simp only [derivedGraphLineInverseIso, Iso.trans_inv, NatTrans.comp_app,
    eqToIso.inv, CategoryTheory.eqToHom_app, Category.assoc]
  rfl

/-- Equality of sections, including on nonreduced bases. -/
@[simp] theorem derivedGraphLineEquiv_inverse_section :
    ((q.derivedGraphLineEquiv n).inverse.obj ((H.derivedGraphLinePullback n).obj K)).1.as =
      H.baseChangeSection ((f.derivedGraphLineEquiv n).inverse.obj K).1.as :=
  Discrete.eq_of_hom ((H.derivedGraphLineInverseIso n).inv.app K).1

/-- The comparison of line bundles is natural in isomorphisms of complexes. -/
def derivedGraphLineInverseSndIso :
    (f.derivedGraphLineEquiv n).inverse ⋙
      CategoryTheory.Prod.snd _ _ ⋙ (InvertibleSheaf.pullback g).core ≅
    H.derivedGraphLinePullback n ⋙ (q.derivedGraphLineEquiv n).inverse ⋙
      CategoryTheory.Prod.snd _ _ :=
  Functor.isoWhiskerRight (H.derivedGraphLineInverseIso n) (CategoryTheory.Prod.snd _ _)

@[simp] theorem derivedGraphLineInverseSndIso_hom_app :
    (H.derivedGraphLineInverseSndIso n).hom.app K =
      ((H.derivedGraphLineInverseIso n).hom.app K).2 := by rfl

@[simp] theorem derivedGraphLineInverseSndIso_inv_app :
    (H.derivedGraphLineInverseSndIso n).inv.app K =
      ((H.derivedGraphLineInverseIso n).inv.app K).2 := by rfl

end CategoryTheory.IsPullback
