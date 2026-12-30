/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Lift
public import QPainleve.CategoryTheory.Triangulated.HomShift.Finite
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

/-- Successive coevaluations with a separate class of inputs at each stage.
At index `i` only maps from that stage into shifts of `E i` must be finite
projective with finite support. Only fibers of the indicated orthogonal
decompositions need to belong to the preceding class. -/
theorem exists_coevaluation_filtration {D : Fin (n + 1) → ObjectProperty C}
    (hD : ∀ (i : Fin n) (T : Triangle C), T ∈ distTriang C → D i.succ T.obj₂ →
      (singleton (E i)).triangEnvelope.leftOrthogonal T.obj₁ →
      (singleton (E i)).triangEnvelopeIter 0 T.obj₃ → D i.castSucc T.obj₁)
    (ht : ∀ i (d : ℤ), d ≠ 0 → Subsingleton (E i ⟶ (E i)⟦d⟧))
    (he : ∀ i, Function.Surjective (algebraMap R (End (E i))))
    (ho : ∀ i j, i < j → ∀ d : ℤ, Subsingleton (E i ⟶ (E j)⟦d⟧))
    (hf : ∀ i, D i.succ ≤ finiteHomShifts R (E i))
    (hp : ∀ i A, D i.succ A → ∀ d : ℤ, Module.Projective R (A ⟶ (E i)⟦d⟧))
    (hx : ∀ x, D (Fin.last n) (X.obj x)) :
    ∃ (L : J ⥤ ComposableArrows C n) (T : ∀ x, (L.obj x).DistinguishedFactors),
      Nonempty (L ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n) ≅ X) ∧
        ∀ x, D 0 (L.obj x).left ∧
          (∀ i, (singleton (E i)).triangEnvelope.leftOrthogonal (L.obj x).left) ∧
          ∀ i, (singleton (E i)).triangEnvelope.leftOrthogonal ((L.obj x).obj i.castSucc) ∧
            (singleton (E i)).triangEnvelopeIter 0 ((T x).obj i) := by
  let P (i : Fin n) := (singleton (E i)).triangEnvelope
  let Q (i : Fin n) := (singleton (E i)).triangEnvelopeIter 0
  have hP (i : Fin n) : Q i ≤ P i := (singleton (E i)).triangEnvelopeIter_le_triangEnvelope 0
  have hQ (i j : Fin n) (hij : i < j) : Q i ≤ (P j).leftOrthogonal :=
    (hP i).trans (triangEnvelope_le_leftOrthogonal_of_subsingleton (ho i j hij))
  have hs' (i : Fin n) : D i.succ ≤ ((P i).leftOrthogonal ⊓ D i.castSucc).extensionProduct
      (Q i) := by
    intro A ha
    obtain ⟨hs, hm⟩ := (finiteHomShifts_iff _ _ _).mp (hf i A ha)
    obtain ⟨B, Z, u, v, w, hT, hb, hz⟩ := (extensionProduct_iff _ _ _).mp
      (extensionProduct_leftOrthogonal_triangEnvelopeIter_zero_of_finite_projective_hom_shift
        (ht i) (he i) hs hm (hp i A ha))
    exact (extensionProduct_iff _ _ _).mpr
      ⟨B, Z, u, v, w, hT, ⟨hb, hD i _ hT ha hb hz⟩, hz⟩
  obtain ⟨L, T, e, h⟩ := exists_filtration_diagram hP hQ (D := D 0) (X := X) fun x ↦
    exists_distinguishedFactors_of_le_extensionProduct (D := D) hQ hs' (hx x)
  refine ⟨L, T, e, fun x ↦ ⟨(h x).1, (h x).2.1, fun i ↦ ⟨?_, (h x).2.2 i⟩⟩⟩
  exact (T x).leftOrthogonal_obj_castSucc (P := P) (h x).2.1
    (fun j k hjk ↦ hQ j k hjk _ ((h x).2.2 j)) i

end CategoryTheory.ComposableArrows
