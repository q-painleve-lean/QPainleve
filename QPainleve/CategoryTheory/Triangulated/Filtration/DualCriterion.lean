/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.SingleDegree
import QPainleve.CategoryTheory.Triangulated.Filtration.Stage
import QPainleve.CategoryTheory.Triangulated.Filtration.Criterion
public import QPainleve.CategoryTheory.Triangulated.HomShift.Target

/-! # Filtrations with prescribed multiplicities from the dual tests -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CategoryTheory.ObjectProperty

universe u w

namespace CategoryTheory

variable {C : Type*} [Category.{u} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

variable {n : ℕ} (E D : Fin n → C) (k : Type u) [Field k] [Linear k C]

variable [HasDerivedCategory.{w} (ModuleCat.{u} k)]

variable [∀ i : ℤ, (shiftFunctor C i).Linear k] [IsIdempotentComplete C]
    (ht : ∀ i (d : ℤ), d ≠ 0 → Subsingleton (E i ⟶ (E i)⟦d⟧))
    (he : ∀ i, Function.Surjective (algebraMap k (End (E i))))
    (ho : ∀ i j, i < j → ∀ d : ℤ, Subsingleton (E i ⟶ (E j)⟦d⟧))
    (hD : (ofObj D).triangEnvelope = (ofObj E).triangEnvelope)
    (hp : ∀ i j, HasHomInDegreeZero k (E i) (D j) (if j = i then 1 else 0))

include ht he ho hD hp in
/-- Suppose the tests generate the same thick subcategory as the semiorthogonal
sequence and pair with it by the Kronecker delta. Concentration of the tests
then constructs a filtration of the entire diagram, identifying its coefficient
diagrams and determining each factor up to isomorphism. -/
theorem ComposableArrows.exists_filtration_of_singleDegreeProperty
    {J : Type*} [Category* J] (X : J ⥤ C) (d : Fin n → ℤ)
    (t : J → Fin n → ℤ) (r : J → Fin n → ℕ)
    (hX : ∀ x i, singleDegreeProperty k (t x i) (r x i)
      ((coevaluationCoefficients k (D i) (d i)).obj (X.obj x))) :
    ∃ (L : J ⥤ ComposableArrows C n) (T : ∀ x, (L.obj x).DistinguishedFactors),
      Nonempty (L ⋙ (evaluation (Fin (n + 1)) C).obj (Fin.last n) ≅ X) ∧
        (∀ i, Nonempty (X ⋙ coevaluationCoefficients k (D i) (d i) ≅
          (L ⋙ (evaluation (Fin (n + 1)) C).obj i.succ) ⋙ coevaluationCoefficients k (E i) (d i))) ∧
        ∀ x, (ofObj E).triangEnvelope.leftOrthogonal (L.obj x).left ∧
          ∀ i, (singleton (E i)).triangEnvelope.leftOrthogonal ((L.obj x).obj i.castSucc) ∧
            singleDegreeProperty k (t x i) (r x i)
              ((coevaluationCoefficients k (E i) (d i)).obj ((L.obj x).obj i.succ)) ∧
            Nonempty ((T x).obj i ≅ ⨁ fun _ : Fin (r x i) ↦ (E i)⟦d i - t x i⟧) := by
  have hmem (i) : (ofObj D).triangEnvelope (E i) := by
    rw [hD]
    exact (ofObj E).le_triangEnvelope _ (ofObj_apply E i)
  have hf (i j) (_ : j < i) : finiteHomShifts k (E j) (E i) :=
    finiteHomShifts_of_mem_triangEnvelope k (hmem j) (fun l ↦
      finiteHomShifts_of_subsingleton_of_ne_zero (hp i l).vanishing (hp i l).finite)
  obtain ⟨L, T, ⟨e⟩, h⟩ := (exists_coevaluation_filtration_iff (X := X) ht he ho hf).mpr
    (fun x i ↦ finiteHomShifts_of_mem_triangEnvelope k (hmem i) (fun l ↦ by
      obtain ⟨hv, hf, -⟩ := (singleDegreeProperty_coevaluationCoefficients_iff _ _ _ _ _ _).mp
        (hX x l)
      exact finiteHomShifts_of_subsingleton_of_ne hv hf))
  have hE (x i) := (singleton (E i)).triangEnvelopeIter_le_triangEnvelope 0 _ (((h x).2 i).2)
  have h₀ (x) := (leftOrthogonal_triangEnvelope_ofObj_iff E (L.obj x).left).mpr (h x).1
  have hz (x i) : ∀ t : ℤ, Subsingleton ((L.obj x).left ⟶ (D i)⟦t⟧) := by
    have H := h₀ x
    rw [← hD, leftOrthogonal_triangEnvelope] at H
    intro t
    have h : (shiftClosure (ofObj D) ℤ) ((D i)⟦t⟧) := ⟨D i, t, Iso.refl _, ofObj_apply _ i⟩
    exact ⟨fun f g ↦ (H f h).trans (H g h).symm⟩
  have diag (i) : HasHomInDegreeZero k (E i) (D i) 1 := by simpa using hp i i
  have off (i x j) (hj : j ≠ i) :
      (singleton (D i)).triangEnvelope.leftOrthogonal ((T x).obj j) := by
    have H := hp j i
    rw [ite_eq_right (Ne.symm hj)] at H
    exact triangEnvelope_le_leftOrthogonal_of_subsingleton H.subsingleton _ (hE x j)
  have hc (i) : Nonempty (X ⋙ coevaluationCoefficients k (D i) (d i) ≅
      (L ⋙ (evaluation (Fin (n + 1)) C).obj i.succ) ⋙ coevaluationCoefficients k (E i) (d i)) := by
    obtain ⟨g⟩ := nonempty_stageCoefficientIso_of_dual k T i (fun x ↦ ((h x).2 i).1)
      (fun x ↦ hE x i) (ht i) (he i) (diag i) (fun x ↦ hz x i) (off i) (d i)
    exact ⟨Functor.isoWhiskerRight e.symm _ ≪≫ g⟩
  refine ⟨L, T, ⟨e⟩, hc, fun x ↦ ⟨h₀ x, fun i ↦ ⟨((h x).2 i).1, ?_, ?_⟩⟩⟩
  · obtain ⟨g⟩ := hc i
    exact (singleDegreeProperty k _ _).prop_of_iso (g.app x) (hX x i)
  exact ((T x).singleDegreeProperty_iff_nonempty_iso_biproduct_shift i
    (hz x i) (off i x) (hE x i) (ht i) (he i) (diag i) (d i) (t x i) (r x i)).mp
      ((singleDegreeProperty k _ _).prop_of_iso
        ((coevaluationCoefficients k (D i) (d i)).mapIso (e.app x).symm) (hX x i))

end CategoryTheory
