/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Coevaluation
public import QPainleve.CategoryTheory.Triangulated.HomShift.Finite
import QPainleve.CategoryTheory.Triangulated.Generators.Finite
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Triangulated.ExtensionClosed

/-!
# When a diagram admits a coevaluation filtration

For a semiorthogonal sequence with finite graded maps between its terms,
finiteness can be checked on the original diagram. Over a field the projectivity
condition is automatic. We do not assume that the sequence generates the category.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- Every object left orthogonal to the shifts of a generator has finite graded
maps to the generator, with empty support. -/
theorem ObjectProperty.leftOrthogonal_triangEnvelope_le_finiteHomShifts
    (R : Type*) [Semiring R] [Linear R C] (E : C) :
    (singleton E).triangEnvelope.leftOrthogonal ≤ finiteHomShifts R E := by
  intro A h
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff] at h
  have (d : ℤ) : Subsingleton (A ⟶ E⟦d⟧) := ⟨fun f g ↦ (h d f).trans (h d g).symm⟩
  exact (finiteHomShifts_iff _ _ _).mpr ⟨Set.finite_empty.subset fun d hd ↦
    (not_nontrivial_iff_subsingleton.mpr (this d) hd).elim, fun d ↦ inferInstance⟩

variable {n : ℕ} {E : Fin n → C} {R : Type*} [CommRing R] [Linear R C]
    [∀ i : ℤ, (shiftFunctor C i).Linear R] [IsNoetherianRing R]
    (ht : ∀ i (d : ℤ), d ≠ 0 → Subsingleton (E i ⟶ (E i)⟦d⟧))
    (he : ∀ i, Function.Surjective (algebraMap R (End (E i))))
    (ho : ∀ i j, i < j → ∀ d : ℤ, Subsingleton (E i ⟶ (E j)⟦d⟧))
    (hf : ∀ i j, j < i → finiteHomShifts R (E j) (E i))

include ht he ho hf in
/-- Only the direction not controlled by semiorthogonality needs a separate
finiteness check. Finiteness then extends to the whole envelope at each index. -/
theorem ObjectProperty.triangEnvelope_le_finiteHomShifts_of_semiorthogonal (i j : Fin n) :
    (singleton (E i)).triangEnvelope ≤ finiteHomShifts R (E j) := by
  rw [triangEnvelope_le_iff, singleton_le_iff]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact leftOrthogonal_triangEnvelope_le_finiteHomShifts R _ _
      (leftOrthogonal_of_subsingleton (ho i j hij))
  · have hi : (singleton (E i)).triangEnvelopeIter 0 (E i) :=
      (singleton (E i)).le_triangEnvelopeIter 0 _ (by simp)
    exact (finiteHomShifts_iff _ _ _).mpr
      ⟨finite_support_hom_shift_of_triangEnvelopeIter_zero_singleton (ht i) hi,
        fun d ↦ finite_hom_of_triangEnvelopeIter_zero_singleton (ht i)
          (End.finite_of_surjective_algebraMap
            ((shiftFunctor C d).surjective_algebraMap_end (he i))) hi⟩
  · exact hf i j hij

namespace ComposableArrows

include ht he ho hf in
/-- A diagram admits a coevaluation filtration exactly when its vertices
have finite graded Hom into each test object. Projectivity is needed only
on the common finiteness locus, for the construction of the filtration. -/
theorem exists_coevaluation_filtration_iff [IsIdempotentComplete C]
    {J : Type*} [Category* J] {X : J ⥤ C}
    (hp : ∀ A, (∀ i, finiteHomShifts R (E i) A) →
      ∀ i (d : ℤ), Module.Projective R (A ⟶ (E i)⟦d⟧)) :
    (∃ (L : J ⥤ ComposableArrows C n) (T : ∀ x, (L.obj x).DistinguishedFactors),
      Nonempty (L ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n) ≅ X) ∧
        ∀ x, (∀ i, (singleton (E i)).triangEnvelope.leftOrthogonal (L.obj x).left) ∧
          ∀ i, (singleton (E i)).triangEnvelope.leftOrthogonal ((L.obj x).obj i.castSucc) ∧
            (singleton (E i)).triangEnvelopeIter 0 ((T x).obj i)) ↔
      ∀ x i, finiteHomShifts R (E i) (X.obj x) := by
  have h (i j : Fin n) := ((singleton (E i)).triangEnvelopeIter_le_triangEnvelope 0).trans
    (triangEnvelope_le_finiteHomShifts_of_semiorthogonal ht he ho hf i j)
  constructor
  · rintro ⟨L, T, ⟨e⟩, hT⟩ x j
    apply (finiteHomShifts R (E j)).prop_of_iso (e.app x)
    exact (T x).prop_obj (P := finiteHomShifts R (E j))
      (leftOrthogonal_triangEnvelope_le_finiteHomShifts _ _ _ ((hT x).1 j)) _
      (fun i _ ↦ h i j _ (((hT x).2 i).2))
  · intro hx
    let D := ⨅ i, finiteHomShifts R (E i)
    have hD (A : C) : D A ↔ ∀ i, finiteHomShifts R (E i) A := by
      simp only [D, iInf_apply, iInf_Prop_eq]
    obtain ⟨L, T, e, hT⟩ := exists_coevaluation_filtration (D := D) (X := X)
      (fun i ↦ le_iInf (h i)) ht he ho
      (fun A ha i ↦ ((finiteHomShifts_iff _ _ _).mp ((hD A).mp ha i)).1)
      (fun A ha i ↦ ((finiteHomShifts_iff _ _ _).mp ((hD A).mp ha i)).2)
      (fun A ha ↦ hp A ((hD A).mp ha)) (fun x ↦ (hD _).mpr (hx x))
    exact ⟨L, T, e, fun x ↦ (hT x).2⟩

end ComposableArrows

end CategoryTheory
