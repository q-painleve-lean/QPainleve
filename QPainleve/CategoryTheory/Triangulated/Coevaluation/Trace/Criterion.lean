/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Criterion
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Finite

/-! # Existence of coevaluation via the covariant test -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    [IsIdempotentComplete C] {J : Type*} [Category* J] {X : J ⥤ C} {F P E : C} {d : ℤ}
    {k : Type*} [CommSemiring k] [Linear k C] [∀ i : ℤ, (shiftFunctor C i).Linear k]
    {τ : (P ⟶ E⟦d⟧) →ₗ[k] k}

/-- Existence of coevaluation triangles detected on the covariant side of the pairing. -/
theorem exists_coevaluation_triangle_diagram_iff_of_bijective_precomp
    [∀ j (n : ℤ), Module.Projective k (X.obj j ⟶ E⟦n⟧)]
    [∀ j (n : ℤ), Module.Free k (P ⟶ (X.obj j)⟦n⟧)]
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hEnd : Function.Surjective (algebraMap k (End E)))
    (hX : ∀ j, Linear.hasTraceDuality τ (X.obj j))
    {s : F ⟶ P} (hs : ∀ j, ∀ i : ℤ, Function.Bijective
      (fun g : P ⟶ (X.obj j)⟦i⟧ ↦ s ≫ g)) :
    (∃ T : J ⥤ Triangle C, Nonempty (T ⋙ Triangle.π₂ ≅ X) ∧
      ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
        ((singleton E).triangEnvelopeIter 0) (T.obj j)) ↔
      ∀ j, Set.Finite {n : ℤ | Nontrivial (F ⟶ (X.obj j)⟦n⟧)} ∧
        ∀ n : ℤ, Module.Finite k (F ⟶ (X.obj j)⟦n⟧) := by
  rw [exists_coevaluation_triangle_diagram_iff ho hEnd]
  refine forall_congr' fun j ↦ and_congr
    ((hX j).finite_support_hom_shift_iff_of_bijective_precomp (hs j)) ?_
  constructor
  · intro h n
    have hh := ((hX j).finite_hom_shift_iff_of_bijective_precomp (d - n) (hs j _)).mp (h _)
    rwa [sub_sub_cancel] at hh
  · exact fun h n ↦ ((hX j).finite_hom_shift_iff_of_bijective_precomp n (hs j _)).mpr (h _)

end CategoryTheory.ObjectProperty
