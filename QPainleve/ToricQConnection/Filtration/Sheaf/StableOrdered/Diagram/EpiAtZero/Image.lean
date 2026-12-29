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

local notation "P" => E.stableEpiAtZeroProperty w d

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
    ((η).app ⟨op X⟩).toFunctor.FullyFaithful := by
  rw [E.stableEpiAtZeroToStable_app_toFunctor]
  exact ObjectProperty.fullyFaithfulιOfLE
    (show (P).prop ⟨op X⟩ ≤ (E.stableProperty w d).prop ⟨op X⟩ from
      fun _ h ↦ (StableOrdered.epiAtZero_iff.mp h).1)

/-- The essential image is characterized by the single zero diagonal on the stable
object itself. -/
@[simp↓] theorem stableEpiAtZeroToStable_essImage_iff (X : C)
    (M : (E.stableProperty w d).Obj ⟨op X⟩) :
    (η).essImageObjectProperty.prop ⟨op X⟩ M ↔
      Epi (Subobject.quotientDiagonal (fun i ↦
        filtration (A := (algebraAt A X).X) M.obj i 0)) := by
  rw [Pseudofunctor.StrongTrans.essImageObjectProperty_prop,
    E.stableEpiAtZeroToStable_app_toFunctor]
  change (((E.stableProperty w d).prop ⟨op X⟩).lift ((P).prop ⟨op X⟩).ι
    (fun N ↦ (StableOrdered.epiAtZero_iff.mp N.property).1)).essImage M ↔ _
  erw [ObjectProperty.essImage_lift, ObjectProperty.essImage_ι,
    ObjectProperty.isoClosure_eq_self, ObjectProperty.prop_inverseImage_iff]
  exact (StableOrdered.epiAtZero_iff).trans (and_iff_right M.property)

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
