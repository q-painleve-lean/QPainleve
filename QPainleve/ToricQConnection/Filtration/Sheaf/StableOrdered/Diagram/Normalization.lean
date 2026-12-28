/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Basic

/-! # Evaluation and normalization of the stable ordered family -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I D : Type*} [Fintype I] {X Y : C}
    {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)

/-- The extra conditions depend only on the integer filtration and
the action. In particular every equality of ordered predicates gives
an equality after imposing the two index conditions. -/
theorem stableProperty_eq_of_property_eq (F : OrderedDiagram A n D)
    (h : E.property w d = F.property w d) :
    E.stableProperty w d = F.stableProperty w d := by
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext X M
  apply propext
  obtain ⟨⟨X⟩⟩ := X
  change (E.stableProperty w d).prop ⟨op X⟩ M ↔ (F.stableProperty w d).prop ⟨op X⟩ M
  rw [stableProperty_iff, stableProperty_iff, isStableOrdered_iff, isStableOrdered_iff]
  exact and_congr_left' (Iff.of_eq (congrArg (fun P ↦ P.prop ⟨op X⟩ M) h))

variable [∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

/-- Equality of ordered predicates suffices for equality of the
stable pseudofunctors, including the coherence maps. -/
theorem stable_eq_of_property_eq (F : OrderedDiagram A n D) (h : E.property w d = F.property w d) :
    E.stable w d = F.stable w d := by
  unfold stable
  congr 1
  exact E.stableProperty_eq_of_property_eq w d F h

/-- Stable ordered modules at one vertex of the diagram. -/
abbrev StableFibre (X : C) :=
  StableOrdered (A := (algebraAt A X).X) (E.j X) w (E.sectionMap X) (E.eigenvalue X) d

@[simp] theorem stable_obj (X : C) :
    (E.stable w d).obj ⟨op X⟩ = Cat.of (E.StableFibre w d X) := by rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
