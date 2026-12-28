/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Forget
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.ToricQConnection.Filtration.Sheaf.BaseChange
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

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

instance (X : LocallyDiscrete Cᵒᵖ) : Balanced ((overDiagram S).obj X) :=
  inferInstanceAs (Balanced (S.obj X.as.unop).Modules)

instance (X : LocallyDiscrete Cᵒᵖ) : Limits.HasImages ((overDiagram S).obj X) :=
  inferInstanceAs (Limits.HasImages (S.obj X.as.unop).Modules)

instance (X : LocallyDiscrete Cᵒᵖ) : Limits.HasEqualizers ((overDiagram S).obj X) :=
  inferInstanceAs (Limits.HasEqualizers (S.obj X.as.unop).Modules)

instance {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y) :
    ((overDiagram S).map f).toFunctor.PreservesEpimorphisms :=
  inferInstanceAs (pullback (S.map f.as.unop)).PreservesEpimorphisms

/-- The algebra of scalars over a scheme of the diagram. -/
abbrev algebraAt (X : C) : Mon (S.obj X).Modules := A.obj (O X)

/-- The comparison of scalars for a morphism in the diagram. -/
abbrev algebraMap (f : X ⟶ Y) : algebraAt A X ⟶ (pullback (S.map f)).mapMon.obj (algebraAt A Y) :=
  A.map f.op.toLoc

/-- Generator families and boundary sections varying with the base. -/
structure Diagram (I D : Type*) where
  /-- Family of generators in each degree. -/
  L : ∀ X, D → (S.obj X).Modules
  /-- The maps into the algebra. -/
  j : ∀ X m, L X m ⟶ (algebraAt A X).X
  /-- The scalar parameter. -/
  q : ∀ X, Γ(S.obj X, ⊤)ˣ
  /-- The distinguished sections. -/
  sectionMap : ∀ X, I → (𝟙_ (S.obj X).Modules ⟶ (algebraAt A X).X)
  /-- The generator comparison over each morphism. -/
  transition : ∀ {X Y : C} (f : X ⟶ Y) (m : D), L X m ⟶ (pullback (S.map f)).obj (L Y m)
  /-- Surjectivity suffices. -/
  [epi : ∀ {X Y : C} (f : X ⟶ Y) (m : D), Epi (transition f m)]
  /-- Compatibility with the maps into the algebra. -/
  map_j : ∀ {X Y : C} (f : X ⟶ Y) m, j X m ≫ (algebraMap A f).hom =
    transition f m ≫ (pullback (S.map f)).map (j Y m)
  /-- The parameters pull back. -/
  map_q : ∀ {X Y : C} (f : X ⟶ Y), (S.map f).appTop ↑(q Y) = ↑(q X)
  /-- Compatibility with the distinguished sections. -/
  map_section : ∀ {X Y : C} (f : X ⟶ Y) i, sectionMap X i ≫ (algebraMap A f).hom =
    ε (pullback (S.map f)) ≫ (pullback (S.map f)).map (sectionMap Y i)

namespace Diagram

attribute [instance] epi

variable {A} (E : Diagram A I D) (w : D → I → ℤ) [Fintype I] (d : I → ℤ) (e : ℤ)

/-- The conditions on each fibre of the diagram. -/
@[expose] def property : (A.labelled I ℤ).ObjectProperty where
  prop X := filteredAt (A := (algebraAt A X.as.unop).X)
    (E.j X.as.unop) w (E.q X.as.unop) (E.sectionMap X.as.unop) d e

instance : (E.property w d e).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms X := inferInstanceAs
    ((filteredAt (A := (algebraAt A X.as.unop).X) (E.j X.as.unop) w (E.q X.as.unop)
      (E.sectionMap X.as.unop) d e).IsClosedUnderIsomorphisms)

end Diagram

end AlgebraicGeometry.Scheme.Modules.Filtration
