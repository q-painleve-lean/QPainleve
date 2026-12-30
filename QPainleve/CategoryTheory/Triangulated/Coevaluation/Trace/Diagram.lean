/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Trace.Basic
public import Mathlib.CategoryTheory.Linear.Yoneda

/-! # A natural isomorphism for coefficient diagrams -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {J : Type*} [Category* J] {X : J ⥤ C} {P E : C} {d : ℤ}
    {k : Type*} [Field k] [Linear k C] {τ : (P ⟶ E⟦d⟧) →ₗ[k] k}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hEnd : Function.Bijective (algebraMap k (End E)))
    {T : J ⥤ Triangle C} (e : T ⋙ Triangle.π₂ ≅ X)
    (hT : ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) (T.obj j))
    (hX : ∀ j, Linear.hasTraceDuality τ (X.obj j))
    (n : ℤ) [(shiftFunctor C n).Linear k] [(shiftFunctor C (d - n)).Linear k]
    {F : C} {s : F ⟶ P} (hs : ∀ j, Function.Bijective
      (fun g : P ⟶ (X.obj j)⟦d - n⟧ ↦ s ≫ g))

/-- The comparison has an inverse natural in the diagram. -/
theorem diagramCoefficientTraceEquiv_symm_naturality {i j : J} (f : i ⟶ j)
    (a : E ⟶ (T.obj i).obj₃⟦-n⟧) :
    (diagramCoefficientTraceEquiv ho hEnd e hT hX n j).symm (a ≫ (T.map f).hom₃⟦-n⟧') =
      (diagramCoefficientTraceEquiv ho hEnd e hT hX n i).symm a ≫ (X.map f)⟦d - n⟧' := by
  apply (diagramCoefficientTraceEquiv ho hEnd e hT hX n j).injective
  rw [LinearEquiv.apply_symm_apply, diagramCoefficientTraceEquiv_naturality,
    LinearEquiv.apply_symm_apply]

/-- Covariant isomorphism identifying the coefficient diagram with morphisms
from F, when precomposition along F ⟶ P is invertible in this degree. -/
def diagramCoefficientIsoOfBijectivePrecomp :
    T ⋙ Triangle.π₃ ⋙ shiftFunctor C (-n) ⋙ (linearCoyoneda k C).obj (.op E) ≅
      X ⋙ shiftFunctor C (d - n) ⋙ (linearCoyoneda k C).obj (.op F) :=
  NatIso.ofComponents (fun j ↦
    ((diagramCoefficientTraceEquiv ho hEnd e hT hX n j).symm.trans
      (LinearEquiv.ofBijective (Linear.leftComp k _ s) (hs j))).toModuleIso)
    (by
      intro i j f
      apply ModuleCat.hom_ext
      ext a
      change s ≫ (diagramCoefficientTraceEquiv ho hEnd e hT hX n j).symm
          (a ≫ (T.map f).hom₃⟦-n⟧') =
        (s ≫ (diagramCoefficientTraceEquiv ho hEnd e hT hX n i).symm a) ≫ (X.map f)⟦d - n⟧'
      rw [diagramCoefficientTraceEquiv_symm_naturality, Category.assoc])

@[simp] theorem diagramCoefficientIsoOfBijectivePrecomp_hom_app (j : J)
    (a : E ⟶ (T.obj j).obj₃⟦-n⟧) :
    dsimp% (diagramCoefficientIsoOfBijectivePrecomp ho hEnd e hT hX n hs).hom.app j a =
      s ≫ (diagramCoefficientTraceEquiv ho hEnd e hT hX n j).symm a := by
  rfl

@[simp] theorem diagramCoefficientIsoOfBijectivePrecomp_inv_app_comp (j : J)
    (a : P ⟶ (X.obj j)⟦d - n⟧) :
    dsimp% (diagramCoefficientIsoOfBijectivePrecomp ho hEnd e hT hX n hs).inv.app j (s ≫ a) =
      diagramCoefficientTraceEquiv ho hEnd e hT hX n j a := by
  let l := LinearEquiv.ofBijective (Linear.leftComp k _ s) (hs j)
  change diagramCoefficientTraceEquiv ho hEnd e hT hX n j (l.symm (l a)) = _
  rw [LinearEquiv.symm_apply_apply]

end CategoryTheory.ObjectProperty
