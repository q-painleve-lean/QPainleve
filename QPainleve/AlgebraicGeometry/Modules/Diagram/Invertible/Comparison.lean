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

/-- The comparison from invertible quasi-coherent modules to lines in the
ambient module categories of the diagram. -/
def linesOnComparison :
    X.op.toPseudofunctor.comp invertiblePseudofunctor ⟶ (linesOn X).fullsubcategory :=
  (linesOn X).lift (X.op.toPseudofunctor.whiskerLeft
    (Pseudofunctor.ObjectProperty.ι isInvertible ≫ Pseudofunctor.ObjectProperty.ι isQuasicoherent))
    (fun _ M ↦ M.property)

@[simp] theorem linesOnComparison_app_toFunctor (i : LocallyDiscrete Iᵒᵖ) :
    ((linesOnComparison X).app i).toFunctor =
      (invertiblePseudofunctorEquiv (X.obj i.as.unop)).functor := by rfl

/-- Forgetting quasi-coherence commutes with the pullback of a line. -/
theorem linesOnComparison_map_app {i j : LocallyDiscrete Iᵒᵖ} (a : i ⟶ j) :
    (X.op.toPseudofunctor.comp invertiblePseudofunctor).map a ≫ (linesOnComparison X).app j =
      (linesOnComparison X).app i ≫ (linesOn X).fullsubcategory.map a := by
  apply Cat.Hom.ext
  rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
    linesOnComparison_app_toFunctor, linesOnComparison_app_toFunctor]
  rfl

@[simp] theorem linesOnComparison_naturality {i j : LocallyDiscrete Iᵒᵖ} (a : i ⟶ j) :
    (linesOnComparison X).naturality a = eqToIso (linesOnComparison_map_app X a) := by
  apply Iso.ext
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext M
  apply CategoryTheory.ObjectProperty.hom_ext
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  rfl

instance linesOnComparison_isEquivalence (i : LocallyDiscrete Iᵒᵖ) :
    ((linesOnComparison X).app i).toFunctor.IsEquivalence := by
  exact inferInstanceAs (invertiblePseudofunctorEquiv (X.obj i.as.unop)).functor.IsEquivalence

end AlgebraicGeometry.Scheme.Modules
