/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Pseudofunctor
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.ToricQConnection.Filtration.Sheaf.BaseChange

/-!
# Filtered modules over a diagram of schemes

A family of algebras with compatible generators and boundary sections
determines a full subpseudofunctor of labelled modules.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open CategoryTheory.Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I D : Type*} {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

/-- Generator families and boundary sections varying with the base. -/
@[ext] structure Diagram (I D : Type*) where
  /-- Family of generators in each degree. -/
  L : ∀ X, D → (S.obj X).Modules
  /-- The maps into the algebra. -/
  j : ∀ X m, L X m ⟶ (algebraAt A X).X
  /-- The scalar parameter. -/
  q : ∀ X, Γ(S.obj X, ⊤)ˣ
  /-- The distinguished sections. -/
  sectionMap : ∀ X, I → (𝟙_ (S.obj X).Modules ⟶ (algebraAt A X).X)
  /-- Each generator inclusion factors through a surjective transition. -/
  exists_transition : ∀ {X Y : C} (f : X ⟶ Y) m,
    ∃ t : L X m ⟶ (pullback (S.map f)).obj (L Y m),
      Epi t ∧ j X m ≫ (algebraAtMap A f).hom = t ≫ (pullback (S.map f)).map (j Y m)
  /-- The parameters pull back. -/
  map_q : ∀ {X Y : C} (f : X ⟶ Y), (S.map f).appTop ↑(q Y) = ↑(q X)
  /-- Compatibility with the distinguished sections. -/
  map_section : ∀ {X Y : C} (f : X ⟶ Y) i, sectionMap X i ≫ (algebraAtMap A f).hom =
    ε (pullback (S.map f)) ≫ (pullback (S.map f)).map (sectionMap Y i)

namespace Diagram

variable {A} (E : Diagram A I D)

/-- A chosen surjective comparison of the generators along a base map. -/
def transition (f : X ⟶ Y) (m : D) : E.L X m ⟶ (pullback (S.map f)).obj (E.L Y m) :=
  (E.exists_transition f m).choose

instance epi_transition (f : X ⟶ Y) (m : D) : Epi (E.transition f m) :=
  (E.exists_transition f m).choose_spec.1

/-- The transition respects the generator maps to the algebra. -/
@[reassoc] theorem transition_map (f : X ⟶ Y) (m : D) :
    E.j X m ≫ (algebraAtMap A f).hom = E.transition f m ≫ (pullback (S.map f)).map (E.j Y m) :=
  (E.exists_transition f m).choose_spec.2

variable (w : D → I → ℤ) [Fintype I] (d : I → ℤ) (e : ℤ)

/-- The conditions on each fibre of the diagram. -/
@[expose] def property : (A.labelled I ℤ).ObjectProperty where
  prop X := filteredAt (A := (algebraAt A X.as.unop).X)
    (E.j X.as.unop) w (E.q X.as.unop) (E.sectionMap X.as.unop) d e

@[simp] theorem property_iff (X : C) (M : Labelled I ℤ (algebraAt A X).X) :
    (E.property w d e).prop (O X) M ↔
      filteredAt (A := (algebraAt A X).X) (E.j X) w (E.q X) (E.sectionMap X) d e M := Iff.rfl

instance : (E.property w d e).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms X := inferInstanceAs
    ((filteredAt (A := (algebraAt A X.as.unop).X) (E.j X.as.unop) w (E.q X.as.unop)
      (E.sectionMap X.as.unop) d e).IsClosedUnderIsomorphisms)

end Diagram

end AlgebraicGeometry.Scheme.Modules.Filtration
