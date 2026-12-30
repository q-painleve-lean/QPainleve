/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Factors
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Desuspension
import QPainleve.CategoryTheory.ComposableArrows.Last

/-!
# Uniqueness of lifts through a semiorthogonal filtration

At each step it suffices to have orthogonality between the preceding
source stage and the new target factor. In particular evaluation at the
last vertex is fully faithful on filtrations adapted to the same sequence
of test classes.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n : ℕ} {M : ComposableArrows C n}
    {N : ComposableArrows C n} {P : Fin n → ObjectProperty C}

namespace DistinguishedFactors

/-- Each stage is left orthogonal to the next test class when the initial
object and the preceding factors are. -/
theorem leftOrthogonal_obj_castSucc (T : M.DistinguishedFactors)
    (h₀ : ∀ i, (P i).leftOrthogonal M.left)
    (ho : ∀ i j, i < j → (P j).leftOrthogonal (T.obj i)) (j : Fin n) :
    (P j).leftOrthogonal (M.obj j.castSucc) :=
  T.prop_obj (h₀ j) _ (fun i hi ↦ ho i j (Fin.succ_le_castSucc_iff.mp hi))

variable [∀ i, (P i).IsStableUnderShiftBy (-1 : ℤ)]

/-- Orthogonality to each target factor makes the map at the final vertex
lift uniquely through the entire filtration. -/
theorem bijective_app_last (U : N.DistinguishedFactors)
    (h : ∀ i, (P i).leftOrthogonal (M.obj i.castSucc)) (hu : ∀ i, P i (U.obj i)) :
    Function.Bijective (fun f : M ⟶ N ↦ f.app (Fin.last n)) := by
  have hb (i : Fin n) := (P i).isColocal_leftOrthogonal_of_obj₃
    (U.distinguished i) (hu i) _ (h i)
  exact ⟨injective_app_last_of_injective_postcomp fun i ↦ (hb i).1,
    surjective_app_last_of_surjective_postcomp fun i ↦ (hb i).2⟩

end DistinguishedFactors

/-- Filtrations whose factors are in the specified classes and whose previous
stages are left orthogonal to those classes. -/
def semiorthogonalFiltrations (P : Fin n → ObjectProperty C) :
    ObjectProperty (ComposableArrows C n) :=
  fun M ↦ ∃ T : M.DistinguishedFactors, ∀ i,
    (P i).leftOrthogonal (M.obj i.castSucc) ∧ P i (T.obj i)

theorem semiorthogonalFiltrations_iff :
    semiorthogonalFiltrations P M ↔ ∃ T : M.DistinguishedFactors, ∀ i,
      (P i).leftOrthogonal (M.obj i.castSucc) ∧ P i (T.obj i) := Iff.rfl

variable [∀ i, (P i).IsStableUnderShiftBy (-1 : ℤ)]

/-- Evaluation at the last vertex is fully faithful even on any smaller
class of semiorthogonal filtrations. -/
noncomputable def fullyFaithfulEvaluationLast {A : ObjectProperty (ComposableArrows C n)}
    (h : A ≤ semiorthogonalFiltrations P) :
    (A.ι ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n)).FullyFaithful := by
  let F := A.ι ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n)
  have hb (X Y : A.FullSubcategory) : Function.Bijective (F.map : (X ⟶ Y) → _) := by
    obtain ⟨_, hx⟩ := h X.obj X.property
    obtain ⟨U, hy⟩ := h Y.obj Y.property
    exact (U.bijective_app_last (P := P) (M := X.obj) (fun i ↦ (hx i).1)
      (fun i ↦ (hy i).2)).comp (A.fullyFaithfulι.homEquiv (X := X) (Y := Y)).bijective
  have : F.Full := ⟨fun {X Y} ↦ (hb X Y).surjective⟩
  have : F.Faithful := ⟨fun {X Y} ↦ (hb X Y).injective⟩
  exact .ofFullyFaithful F

end CategoryTheory.ComposableArrows
