/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
public import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# Shifted coefficients of an orthogonal decomposition

For a triangle B → X → Y → B[1] with B left orthogonal to a shift-stable
class P, the coefficient Y[-d] represents maps from X to objects in P
shifted by d. The comparison is natural in morphisms of triangles.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

namespace ObjectProperty

variable (R : Type*) [Semiring R] [Linear R C]
    {P : ObjectProperty C} [P.IsStableUnderShift ℤ] {T U : Triangle C}
    (hT : T ∈ distTriang _) (hB : P.leftOrthogonal T.obj₁)
    {E F : C} (hE : P E) (d : ℤ) [(shiftFunctor C d).Linear R]

/-- Pull a map on the shifted coefficient back along the universal arrow. -/
def coefficientHomEquiv : (T.obj₃⟦-d⟧ ⟶ E) ≃ₗ[R] (T.obj₂ ⟶ E⟦d⟧) :=
  ((shiftFunctor C d).homLinearEquiv R _ _).trans <|
    (Linear.homCongr R ((shiftFunctorCompIsoId C (-d) d (neg_add_cancel d)).app T.obj₃)
      (Iso.refl _)).trans <|
      LinearEquiv.ofBijective (Linear.leftComp R _ T.mor₂)
        ((P.leftOrthogonal_obj₁_iff_isLocal hT).mp hB _ (P.le_shift d E hE))

@[simp] theorem coefficientHomEquiv_apply (g : T.obj₃⟦-d⟧ ⟶ E) :
    coefficientHomEquiv R hT hB hE d g =
      T.mor₂ ≫ (shiftFunctorCompIsoId C (-d) d (neg_add_cancel d)).inv.app T.obj₃ ≫ g⟦d⟧' := by
  simp [coefficientHomEquiv, Linear.homCongr_apply]
  rfl

/-- Functoriality in the target. -/
theorem coefficientHomEquiv_comp (hF : P F) (g : T.obj₃⟦-d⟧ ⟶ E) (f : E ⟶ F) :
    coefficientHomEquiv R hT hB hF d (g ≫ f) =
      coefficientHomEquiv R hT hB hE d g ≫ f⟦d⟧' := by
  simp

/-- Precomposition on the coefficient corresponds to precomposition on
the middle object. -/
theorem coefficientHomEquiv_naturality (hU : U ∈ distTriang _)
    (hA : P.leftOrthogonal U.obj₁) (f : T ⟶ U) (g : U.obj₃⟦-d⟧ ⟶ E) :
    coefficientHomEquiv R hT hB hE d (f.hom₃⟦-d⟧' ≫ g) =
      f.hom₂ ≫ coefficientHomEquiv R hU hA hE d g := by
  simp only [coefficientHomEquiv_apply, Functor.map_comp]
  rw [← Category.assoc f.hom₂, ← f.comm₂, Category.assoc]
  have e := (shiftFunctorCompIsoId C (-d) d (neg_add_cancel d)).inv.naturality f.hom₃
  simp only [Functor.id_map, Functor.comp_map] at e
  rw [← Category.assoc f.hom₃, e, Category.assoc]

end ObjectProperty

end CategoryTheory
