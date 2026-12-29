/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.EpiAtZero
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Normalization

/-! # The subfamily defined by simultaneous lifting of principal parts -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram

open RayDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I D : Type*} [Fintype I]
    {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)

/-- Independence of the references used in the ordered data extends to the
surjective locus. -/
theorem stableEpiAtZeroProperty_eq_of_property_eq (F : OrderedDiagram A n D)
    (h : E.property w d = F.property w d) :
    E.stableEpiAtZeroProperty w d = F.stableEpiAtZeroProperty w d := by
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext X M
  apply propext
  obtain ⟨⟨X⟩⟩ := X
  rw [StableOrdered.epiAtZero_iff, StableOrdered.epiAtZero_iff]
  exact and_congr_left' (Iff.of_eq (congrArg (fun p ↦ p.prop ⟨op X⟩ M)
    (E.stableProperty_eq_of_property_eq w d F h)))

variable [∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

local notation "η" => OrderedDiagram.stableEpiAtZeroToStable E w d

/-- The extra lifting condition imposes no restrictions on morphisms. -/
def fullyFaithfulStableEpiAtZeroToStable (X : C) :
    ((η).app ⟨op X⟩).toFunctor.FullyFaithful :=
  Pseudofunctor.ObjectProperty.fullyFaithfulιOfLE
    (P := E.stableEpiAtZeroProperty w d) (Q := E.stableProperty w d)
      (E.stableEpiAtZeroProperty_le_stableProperty w d) ⟨op X⟩

/-- The essential image is characterized by the single zero diagonal on the stable
object itself. -/
@[simp↓] theorem stableEpiAtZeroToStable_essImage_iff (X : C)
    (M : (E.stableProperty w d).Obj ⟨op X⟩) :
    (η).essImageObjectProperty.prop ⟨op X⟩ M ↔
      Epi (Subobject.quotientDiagonal (fun i ↦
        filtration (A := (algebraAt A X).X) M.obj i 0)) := by
  refine (Pseudofunctor.ObjectProperty.ιOfLE_essImage_iff
    (P := E.stableEpiAtZeroProperty w d) (Q := E.stableProperty w d)
      (E.stableEpiAtZeroProperty_le_stableProperty w d) ⟨op X⟩ M).trans ?_
  refine (E.stableEpiAtZeroProperty_iff w d X M.obj).trans ?_
  exact (StableOrdered.epiAtZero_iff).trans (and_iff_right M.property)

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
