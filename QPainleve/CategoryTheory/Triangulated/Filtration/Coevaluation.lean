/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Lift
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Existence

/-!
# Coevaluation along a semiorthogonal sequence

The indexing order is the order of the factors in the resulting filtration.
We split off the last factor first. Only the maps *into* the selected objects
need satisfy a finiteness hypothesis.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n : ℕ}
    [IsIdempotentComplete C] {J : Type*} [Category* J] {X : J ⥤ C}
    {E : Fin n → C} {R : Type*} [CommSemiring R] [Linear R C]
    [∀ i : ℤ, (shiftFunctor C i).Linear R]

/-- Successive coevaluations in a class closed under taking fibers.
The projectivity and support conditions are pointwise, with no uniform bound
over the class or over the diagram. -/
theorem exists_coevaluation_filtration {D : ObjectProperty C}
    [D.IsTriangulatedClosed₁] [D.IsClosedUnderIsomorphisms]
    (hD : ∀ i, (singleton (E i)).triangEnvelopeIter 0 ≤ D)
    (ht : ∀ i (d : ℤ), d ≠ 0 → Subsingleton (E i ⟶ (E i)⟦d⟧))
    (he : ∀ i, Function.Surjective (algebraMap R (End (E i))))
    (ho : ∀ i j, i < j → ∀ d : ℤ, Subsingleton (E i ⟶ (E j)⟦d⟧))
    (hs : ∀ A, D A → ∀ i, Set.Finite {d : ℤ | Nontrivial (A ⟶ (E i)⟦d⟧)})
    (hf : ∀ A, D A → ∀ i (d : ℤ), Module.Finite R (A ⟶ (E i)⟦d⟧))
    (hp : ∀ A, D A → ∀ i (d : ℤ), Module.Projective R (A ⟶ (E i)⟦d⟧))
    (hx : ∀ x, D (X.obj x)) :
    ∃ (L : J ⥤ ComposableArrows C n) (T : ∀ x, (L.obj x).DistinguishedFactors),
      Nonempty (L ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n) ≅ X) ∧
        ∀ x, D (L.obj x).left ∧
          (∀ i, (singleton (E i)).triangEnvelope.leftOrthogonal (L.obj x).left) ∧
          ∀ i, (singleton (E i)).triangEnvelope.leftOrthogonal ((L.obj x).obj i.castSucc) ∧
            (singleton (E i)).triangEnvelopeIter 0 ((T x).obj i) := by
  let P (i : Fin n) := (singleton (E i)).triangEnvelope
  let Q (i : Fin n) := (singleton (E i)).triangEnvelopeIter 0
  have hP (i : Fin n) : Q i ≤ P i := (singleton (E i)).triangEnvelopeIter_le_triangEnvelope 0
  have hQ (i j : Fin n) (hij : i < j) : Q i ≤ (P j).leftOrthogonal :=
    (hP i).trans (triangEnvelope_le_leftOrthogonal_of_subsingleton (ho i j hij))
  have hs' (i : Fin n) : D ≤ (P i).leftOrthogonal.extensionProduct (Q i) :=
    fun A ha ↦
      extensionProduct_leftOrthogonal_triangEnvelopeIter_zero_of_finite_projective_hom_shift
        (ht i) (he i) (hs A ha i) (hf A ha i) (hp A ha i)
  obtain ⟨L, T, e, h⟩ := exists_filtration_diagram hP hQ (D := D) (X := X) fun x ↦
    exists_distinguishedFactors_of_le_extensionProduct hD hQ hs' (hx x)
  refine ⟨L, T, e, fun x ↦ ⟨(h x).1, (h x).2.1, fun i ↦ ⟨?_, (h x).2.2 i⟩⟩⟩
  exact (T x).leftOrthogonal_obj_castSucc (P := P) (h x).2.1
    (fun j k hjk ↦ hQ j k hjk _ ((h x).2.2 j)) i

end CategoryTheory.ComposableArrows
