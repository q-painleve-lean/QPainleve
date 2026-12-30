/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Precomp

/-! # Successive semiorthogonal decompositions

Take the last projection first. Each earlier projection leaves the later
orthogonality conditions intact. The classes of allowed factors may be smaller
than the classes against which orthogonality is tested.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n : ℕ}

variable {D : Fin (n + 1) → ObjectProperty C}
    {P Q : Fin n → ObjectProperty C} [∀ i, (P i).leftOrthogonal.IsTriangulatedClosed₁]

/-- Decompositions between successive classes give a filtration with all
the prescribed factors. Its left endpoint is left orthogonal to all test classes.
No generation assumption on the test classes is needed. -/
theorem exists_distinguishedFactors_of_le_extensionProduct
    (ho : ∀ i j, i < j → Q i ≤ (P j).leftOrthogonal)
    (hs : ∀ i, D i.succ ≤ ((P i).leftOrthogonal ⊓ D i.castSucc).extensionProduct (Q i))
    {X : C} (hx : D (Fin.last n) X) :
    ∃ (M : ComposableArrows C n) (T : M.DistinguishedFactors), Nonempty (M.right ≅ X) ∧
      D 0 M.left ∧ (∀ i, (P i).leftOrthogonal M.left) ∧ ∀ i, Q i (T.obj i) := by
  induction n with
  | zero =>
    let T : (mk₀ X).DistinguishedFactors :=
      ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    exact ⟨_, T, ⟨Iso.refl _⟩, hx, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨M, T, e, hm, hp, hq⟩ := ih (D := fun i ↦ D i.succ)
      (P := fun i ↦ P i.succ) (Q := fun i ↦ Q i.succ)
      (fun i j hij ↦ ho i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
      (fun i ↦ hs i.succ) hx
    obtain ⟨A, B, u, v, w, ht, ha, hb⟩ := (extensionProduct_iff _ _ _).mp (hs 0 _ hm)
    refine ⟨_, T.precomp ht, e, ha.2, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha.1
      | succ i =>
        exact (P i.succ).leftOrthogonal.ext_of_isTriangulatedClosed₁ _ ht
          (hp i) (ho 0 _ (Fin.succ_pos i) _ hb)
    · intro i
      cases i using Fin.cases with
      | zero => exact hb
      | succ i => exact hq i

end CategoryTheory.ComposableArrows
