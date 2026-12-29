/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Projection

/-! # The stable essential image inside the ordered problem -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I D : Type*}
    {n : I → ℕ} (E : OrderedDiagram A n D)
variable [Fintype I] (w : D → I → ℤ) (d : ∀ i, Fin (n i) → ℕ)
    [hA : ∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

local notation "η" => E.stableToOrdered w d

/-- All labelled isomorphisms between stable objects lift uniquely. -/
def fullyFaithfulStableToOrdered (Y : C) :
    ((η).app ⟨op Y⟩).toFunctor.FullyFaithful := by
  rw [E.stableToOrdered_app_toFunctor]
  exact ObjectProperty.fullyFaithfulιOfLE
    (show (E.stableProperty w d).prop ⟨op Y⟩ ≤ (E.property w d).prop ⟨op Y⟩ from
      fun _ h ↦ h.toIsOrdered)

/-- Membership in the essential image is intrinsic, including for objects
presented by isomorphic labelled diagrams. -/
@[simp↓] theorem stableToOrdered_essImage_iff (Y : C) (M : E.Fibre w d Y) :
    (η).essImageObjectProperty.prop ⟨op Y⟩ M ↔
      (E.stableProperty w d).prop ⟨op Y⟩ M.obj := by
  rw [Pseudofunctor.StrongTrans.essImageObjectProperty_prop,
    E.stableToOrdered_app_toFunctor]
  change (((E.property w d).prop ⟨op Y⟩).lift ((E.stableProperty w d).prop ⟨op Y⟩).ι
    (fun N ↦ N.property.toIsOrdered)).essImage M ↔ _
  erw [ObjectProperty.essImage_lift, ObjectProperty.essImage_ι,
    ObjectProperty.isoClosure_eq_self, ObjectProperty.prop_inverseImage_iff]
  rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
