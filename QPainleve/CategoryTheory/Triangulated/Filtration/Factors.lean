/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Testing a single factor of a finite filtration

A target orthogonal to the initial term and all but one factor tests
exactly that factor. No splitting of the filtration is required.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] {n : ℕ} {M : ComposableArrows C n}
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [HasZeroObject C] [Pretriangulated C]

/-- Chosen cones of the successive arrows of a finite diagram. -/
structure DistinguishedFactors (M : ComposableArrows C n) where
  /-- Cone of the arrow from stage i to stage i + 1. -/
  obj : Fin n → C
  /-- Projection from the next stage to its new factor. -/
  π (i : Fin n) : M.obj i.succ ⟶ obj i
  /-- Connecting morphism to the suspension of the previous stage. -/
  δ (i : Fin n) : obj i ⟶ (M.obj i.castSucc)⟦(1 : ℤ)⟧
  distinguished (i : Fin n) :
    Triangle.mk (M.map (homOfLE i.castSucc_le_succ)) (π i) (δ i) ∈ distTriang _

namespace DistinguishedFactors

variable (T : M.DistinguishedFactors) {P : ObjectProperty C}

/-- An extension-closed property propagates up to any stage. -/
theorem prop_obj [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms]
    (h₀ : P M.left) (j : Fin (n + 1)) (h : ∀ i : Fin n, i.succ ≤ j → P (T.obj i)) :
    P (M.obj j) := by
  induction j using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    exact P.ext_of_isTriangulatedClosed₂ _ (T.distinguished i)
      (ih fun l hl ↦ h l (hl.trans i.castSucc_le_succ)) (h i le_rfl)

variable [P.IsStableUnderShift ℤ]

/-- Passing all the later factors does not change maps into the test class. -/
theorem isLocal_map_to_last (j : Fin (n + 1))
    (h : ∀ i : Fin n, j ≤ i.castSucc → P.leftOrthogonal (T.obj i)) :
    P.isLocal (M.map (homOfLE (Fin.le_last j))) := by
  induction j using Fin.reverseInduction with
  | last =>
    change P.isLocal (M.map (𝟙 (Fin.last n)))
    rw [Functor.map_id]
    exact P.isLocal.id_mem _
  | cast i ih =>
    rw [show homOfLE (Fin.le_last i.castSucc) =
      homOfLE i.castSucc_le_succ ≫ homOfLE (Fin.le_last i.succ) from rfl, Functor.map_comp]
    exact P.isLocal.comp_mem _ _ ((P.leftOrthogonal_obj₃_iff_isLocal
      (T.distinguished i)).mp (h i le_rfl)) (ih fun j hj ↦ h j (i.castSucc_le_succ.trans hj))

variable (i : Fin n) (h₀ : P.leftOrthogonal M.left)

include h₀ in
/-- At the selected step, the projection to the factor induces a
bijection on maps to the test class. -/
theorem isLocal_π (h : ∀ j, j < i → P.leftOrthogonal (T.obj j)) : P.isLocal (T.π i) :=
  (P.leftOrthogonal_obj₁_iff_isLocal (T.distinguished i)).mp
    (T.prop_obj h₀ _ (fun j hj ↦ h j (Fin.succ_le_castSucc_iff.mp hj)))

/-- Restriction to the selected step is a bijection on maps to the test class. -/
theorem isLocal_succ_to_last (h : ∀ j, i < j → P.leftOrthogonal (T.obj j)) :
    P.isLocal (M.map (homOfLE (Fin.le_last i.succ))) :=
  T.isLocal_map_to_last _ (fun j hj ↦ h j (Fin.succ_le_castSucc_iff.mp hj))

variable (h : ∀ j, j ≠ i → P.leftOrthogonal (T.obj j))
    (R : Type*) [Semiring R] [Linear R C] {F : C} (hF : P F)

/-- Identify maps out of the selected factor with maps out of the final object,
using restriction along the filtration and the projection to the factor. -/
def homLinearEquiv : (T.obj i ⟶ F) ≃ₗ[R] (M.right ⟶ F) :=
  (LinearEquiv.ofBijective (Linear.leftComp R F (T.π i))
    (T.isLocal_π i h₀ (fun j hj ↦ h j hj.ne) F hF)).trans
    (LinearEquiv.ofBijective (Linear.leftComp R F (M.map (homOfLE (Fin.le_last i.succ))))
      (T.isLocal_succ_to_last i (fun j hj ↦ h j hj.ne') F hF)).symm

@[reassoc (attr := simp)]
theorem comp_homLinearEquiv (f : T.obj i ⟶ F) :
    M.map (homOfLE (Fin.le_last i.succ)) ≫ T.homLinearEquiv i h₀ h R hF f = T.π i ≫ f :=
  (LinearEquiv.ofBijective (Linear.leftComp R F (M.map (homOfLE (Fin.le_last i.succ))))
    (T.isLocal_succ_to_last i (fun j hj ↦ h j hj.ne') F hF)).apply_symm_apply _

end DistinguishedFactors

end CategoryTheory.ComposableArrows
