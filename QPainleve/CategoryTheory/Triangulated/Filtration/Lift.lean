/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Existence
public import QPainleve.CategoryTheory.Triangulated.Filtration.Orthogonal
import QPainleve.CategoryTheory.Functor.Whiskering

/-! # Lifting diagrams through semiorthogonal filtrations -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n : ℕ}
    {J : Type*} [Category* J] {P Q : Fin n → ObjectProperty C}
    [∀ i, (P i).IsStableUnderShiftBy (-1 : ℤ)]

/-- Pointwise filtrations can be assembled into a diagram. The initial class
and the prescribed factor classes are retained, even if they are not closed
under isomorphisms. -/
theorem exists_filtration_diagram {D : ObjectProperty C} (hP : ∀ i, Q i ≤ P i)
    (ho : ∀ i j, i < j → Q i ≤ (P j).leftOrthogonal)
    {X : J ⥤ C}
    (hx : ∀ x, ∃ (M : ComposableArrows C n) (T : M.DistinguishedFactors),
      Nonempty (M.right ≅ X.obj x) ∧ D M.left ∧
        (∀ i, (P i).leftOrthogonal M.left) ∧ ∀ i, Q i (T.obj i)) :
    ∃ (L : J ⥤ ComposableArrows C n) (T : ∀ x, (L.obj x).DistinguishedFactors),
      Nonempty (L ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n) ≅ X) ∧
        ∀ x, D (L.obj x).left ∧ (∀ i, (P i).leftOrthogonal (L.obj x).left) ∧
          ∀ i, Q i ((T x).obj i) := by
  let A : ObjectProperty (ComposableArrows C n) := fun M ↦
    ∃ T : M.DistinguishedFactors, D M.left ∧
      (∀ i, (P i).leftOrthogonal M.left) ∧ ∀ i, Q i (T.obj i)
  have ha : A ≤ semiorthogonalFiltrations P := by
    rintro M ⟨T, -, h₀, ht⟩
    refine semiorthogonalFiltrations_iff.mpr ⟨T, fun i ↦ ⟨?_, hP i _ (ht i)⟩⟩
    exact T.leftOrthogonal_obj_castSucc h₀ (fun i j hij ↦ ho i j hij _ (ht i)) i
  let F := A.ι ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n)
  have : F.Full := (fullyFaithfulEvaluationLast ha).full
  have : F.Faithful := (fullyFaithfulEvaluationLast ha).faithful
  have he (x : J) : F.essImage (X.obj x) := by
    obtain ⟨M, T, e, ht⟩ := hx x
    exact ⟨⟨M, T, ht⟩, e⟩
  let L := Functor.essImage.liftFunctor X F he
  refine ⟨L ⋙ A.ι, fun x ↦ (L.obj x).property.choose,
    ⟨Functor.essImage.liftFunctorCompIso X F he⟩, fun x ↦ (L.obj x).property.choose_spec⟩

/-- A natural transformation on final vertices lifts uniquely. The source
only needs orthogonality of its stages, and only the target needs chosen
factors. In particular neither diagram has to lie in the same full subcategory
as the other. -/
theorem existsUnique_whiskerRight_evaluation_last {L N : J ⥤ ComposableArrows C n}
    (T : ∀ x, (N.obj x).DistinguishedFactors)
    (h : ∀ x i, (P i).leftOrthogonal ((L.obj x).obj i.castSucc))
    (ht : ∀ x i, P i ((T x).obj i))
    (α : L ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n) ⟶
      N ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n)) :
    ∃! φ : L ⟶ N, Functor.whiskerRight φ ((evaluation (Fin (n + 1)) C).obj (Fin.last n)) = α := by
  let H := (evaluation (Fin (n + 1)) C).obj (Fin.last n)
  have hb (x y : J) : Function.Bijective (H.map : (L.obj x ⟶ N.obj y) → _) :=
    (T y).bijective_app_last (h x) (ht y)
  exact (Function.bijective_iff_existsUnique (fun φ : L ⟶ N ↦ Functor.whiskerRight φ H)).mp
    ⟨Functor.injective_whiskerRight_of_injective_map H (fun x ↦ (hb x x).injective),
      Functor.surjective_whiskerRight_of_surjective_map H (fun x ↦ (hb x x).surjective)
        (fun {x y} _ ↦ (hb x y).injective)⟩ α

end CategoryTheory.ComposableArrows
