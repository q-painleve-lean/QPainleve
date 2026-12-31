/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Precomposition
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor
import QPainleve.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-! # Restriction of ordered modules along a diagram of schemes -/

public noncomputable section

open CategoryTheory Bicategory Opposite
open TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram

variable {C D : Type*} [Category* C] [Category* D] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I M : Type*} {n : I → ℕ}
    (E : OrderedDiagram A n M) (P : D ⥤ C)

/-- Restrict all generators, boundary operators and ordered eigenvalues along a functor. -/
def precomp : OrderedDiagram (S := P ⋙ S)
    (A.precomp (S := S.op) (F := modulesPseudofunctor) P.op) n M where
  L X := E.L (P.obj X)
  j X := E.j (P.obj X)
  sectionMap X := E.sectionMap (P.obj X)
  eigenvalue X := E.eigenvalue (P.obj X)
  map_image f := E.map_image (P.map f)
  map_ray f := E.map_ray (P.map f)

@[simp] theorem precomp_L (X : D) (m : M) :
    (E.precomp P).L X m = E.L (P.obj X) m := by rfl

@[simp] theorem precomp_j (X : D) (m : M) :
    (E.precomp P).j X m = eqToHom (E.precomp_L P X m) ≫ E.j (P.obj X) m := by
  exact (Category.id_comp (E.j (P.obj X) m)).symm

@[simp] theorem precomp_sectionMap (X : D) (i : I) :
    (E.precomp P).sectionMap X i = E.sectionMap (P.obj X) i := by rfl

@[simp] theorem precomp_eigenvalue (X : D) (i : I) (l : Fin (n i)) :
    (E.precomp P).eigenvalue X i l = E.eigenvalue (P.obj X) i l := by rfl

open CategoryTheory.Limits

local instance (X : LocallyDiscrete Scheme.{u}ᵒᵖ) : Balanced (modulesPseudofunctor.obj X) :=
  inferInstanceAs (Balanced X.as.unop.Modules)

local instance (X : LocallyDiscrete Scheme.{u}ᵒᵖ) : HasImages (modulesPseudofunctor.obj X) :=
  inferInstanceAs (HasImages X.as.unop.Modules)

local instance (X : LocallyDiscrete Scheme.{u}ᵒᵖ) : HasEqualizers (modulesPseudofunctor.obj X) :=
  inferInstanceAs (HasEqualizers X.as.unop.Modules)

local instance {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y) :
    (modulesPseudofunctor.map f).toFunctor.PreservesEpimorphisms :=
  inferInstanceAs (pullback f.as.unop).PreservesEpimorphisms

variable (w : M → I → ℤ) (d : ∀ i, Fin (n i) → ℕ)

/-- Restricting the ordered diagram gives exactly the pullback pseudofunctor,
including the unit and composition comparisons. -/
@[simp] theorem ordered_precomp :
    (E.precomp P).ordered w d = P.op.toPseudofunctor.comp (E.ordered w d) := by
  unfold ordered
  rw [← A.precompProperty_fullsubcategory (S := S.op) (F := modulesPseudofunctor)
    P.op (E.property w d)]
  congr 1
  apply Pseudofunctor.ObjectProperty.ext
  intro X V
  rw [Pseudofunctor.MonoidFamily.precompProperty_prop]
  rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
