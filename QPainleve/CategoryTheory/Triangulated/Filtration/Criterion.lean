/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Coevaluation
public import QPainleve.CategoryTheory.Triangulated.HomShift.Orthogonal
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.CategoryTheory.Triangulated.ExtensionClosed

/-!
# When a diagram admits a coevaluation filtration

Over a commutative semisimple ring, finite graded maps between terms of a
semiorthogonal sequence allow finiteness to be checked on the original diagram.
Over other coefficient rings, `exists_coevaluation_filtration` instead requires
finite projectivity at each step. We do not assume that the sequence generates the category.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

variable {n : ℕ} {E : Fin n → C} {R : Type*} [CommRing R] [Linear R C]
    [∀ i : ℤ, (shiftFunctor C i).Linear R]
    (ht : ∀ i (d : ℤ), d ≠ 0 → Subsingleton (E i ⟶ (E i)⟦d⟧))
    (he : ∀ i, Function.Surjective (algebraMap R (End (E i))))
    (ho : ∀ i j, i < j → ∀ d : ℤ, Subsingleton (E i ⟶ (E j)⟦d⟧))
    (hf : ∀ i j, j < i → finiteHomShifts R (E j) (E i))

namespace ComposableArrows

include ht he ho hf in
/-- Over a Noetherian ring, finite graded Hom is necessary at every stage.
The factors may lie anywhere in the corresponding thick envelopes. -/
theorem DistinguishedFactors.finiteHomShifts_obj [IsNoetherianRing R]
    {M : ComposableArrows C n} (T : M.DistinguishedFactors)
    (j : Fin n) (h₀ : (singleton (E j)).triangEnvelope.leftOrthogonal M.left)
    (k : Fin (n + 1)) (h : ∀ i : Fin n, i.succ ≤ k → (singleton (E i)).triangEnvelope (T.obj i)) :
    finiteHomShifts R (E j) (M.obj k) :=
  T.prop_obj (P := finiteHomShifts R (E j))
    (leftOrthogonal_triangEnvelope_le_finiteHomShifts _ _ _ h₀) k
    (fun i hi ↦ triangEnvelope_le_finiteHomShifts_of_semiorthogonal ht he ho hf i j _ (h i hi))

include ht he ho hf in
/-- Over a commutative semisimple ring, a diagram admits a coevaluation filtration
exactly when its vertices have finite graded Hom into each test object. Semisimplicity
ensures projectivity of the Hom modules at the intermediate stages. -/
theorem exists_coevaluation_filtration_iff [IsSemisimpleRing R] [IsIdempotentComplete C]
    {J : Type*} [Category* J] {X : J ⥤ C} :
    (∃ (L : J ⥤ ComposableArrows C n) (T : ∀ x, (L.obj x).DistinguishedFactors),
      Nonempty (L ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n) ≅ X) ∧
        ∀ x, (∀ i, (singleton (E i)).triangEnvelope.leftOrthogonal (L.obj x).left) ∧
          ∀ i, (singleton (E i)).triangEnvelope.leftOrthogonal ((L.obj x).obj i.castSucc) ∧
            (singleton (E i)).triangEnvelopeIter 0 ((T x).obj i)) ↔
      ∀ x i, finiteHomShifts R (E i) (X.obj x) := by
  constructor
  · rintro ⟨L, T, ⟨e⟩, hT⟩ x j
    apply (finiteHomShifts R (E j)).prop_of_iso (e.app x)
    exact (T x).finiteHomShifts_obj ht he ho hf j ((hT x).1 j) _
      (fun i _ ↦ (singleton (E i)).triangEnvelopeIter_le_triangEnvelope 0 _ (((hT x).2 i).2))
  · intro hx
    have h (i j : Fin n) := ((singleton (E i)).triangEnvelopeIter_le_triangEnvelope 0).trans
      (triangEnvelope_le_finiteHomShifts_of_semiorthogonal ht he ho hf i j)
    let D := ⨅ i, finiteHomShifts R (E i)
    have hD (A : C) : D A ↔ ∀ i, finiteHomShifts R (E i) A := by
      simp only [D, iInf_apply, iInf_Prop_eq]
    obtain ⟨L, T, e, hT⟩ := exists_coevaluation_filtration (D := fun _ ↦ D) (X := X)
      (fun i T hT ha _ hb ↦ D.ext_of_isTriangulatedClosed₁ T hT ha
        ((hD _).mpr fun j ↦ h i j _ hb)) ht he ho
      (fun i A ha ↦ (hD A).mp ha i)
      (fun _ _ _ _ ↦ Module.projective_of_isSemisimpleRing R _) (fun x ↦ (hD _).mpr (hx x))
    exact ⟨L, T, e, fun x ↦ (hT x).2⟩

end ComposableArrows

end CategoryTheory
