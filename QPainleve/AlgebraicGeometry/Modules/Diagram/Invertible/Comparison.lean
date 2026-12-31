/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.ObjectProperty

/-!
# Comparing lines on a diagram with pullbacks of invertible sheaves

The two models differ by a witness of quasi-coherence. The comparison
forgets this witness and preserves the underlying module and its pullbacks.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {I : Type*} [Category* I] (X : I ⥤ Scheme.{u})

-- The components occur in the types of the naturality formulas below.
/-- The comparison from invertible quasi-coherent modules to lines in the
ambient module categories of the diagram. -/
@[expose] def linesOnComparison :
    X.op.toPseudofunctor.comp invertiblePseudofunctor ⟶ (linesOn X).fullsubcategory :=
  (linesOn X).lift (X.op.toPseudofunctor.whiskerLeft
    (Pseudofunctor.ObjectProperty.ι isInvertible ≫ Pseudofunctor.ObjectProperty.ι isQuasicoherent))
    (fun _ M ↦ M.property)

@[simp] theorem linesOnComparison_app_toFunctor (i : LocallyDiscrete Iᵒᵖ) :
    ((linesOnComparison X).app i).toFunctor =
      (invertiblePseudofunctorEquiv (X.obj i.as.unop)).functor := by rfl

@[simp] theorem linesOnComparison_naturality_hom_app_hom {i j : LocallyDiscrete Iᵒᵖ} (a : i ⟶ j)
    (M : (X.op.toPseudofunctor.comp invertiblePseudofunctor).obj i) :
    (((linesOnComparison X).naturality a).hom.toNatTrans.app M).hom =
      𝟙 ((pullback (X.map a.as.unop)).obj M.obj.obj) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  rfl

@[simp] theorem linesOnComparison_naturality_inv_app_hom {i j : LocallyDiscrete Iᵒᵖ} (a : i ⟶ j)
    (M : (X.op.toPseudofunctor.comp invertiblePseudofunctor).obj i) :
    (((linesOnComparison X).naturality a).inv.toNatTrans.app M).hom =
      𝟙 ((pullback (X.map a.as.unop)).obj M.obj.obj) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  rfl

instance linesOnComparison_isEquivalence (i : LocallyDiscrete Iᵒᵖ) :
    ((linesOnComparison X).app i).toFunctor.IsEquivalence := by
  exact inferInstanceAs (invertiblePseudofunctorEquiv (X.obj i.as.unop)).functor.IsEquivalence

end AlgebraicGeometry.Scheme.Modules
