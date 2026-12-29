/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Pseudofunctor
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Arrows

/-!
# Ordered filtrations over a diagram of schemes

Generator images and normalized ray data are allowed to vary with the
base. Transition scalars only witness preservation of the flag conditions.
They are absent from the reindexing functors and their coherence maps.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits (imageSubobject)
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open CategoryTheory.Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I D : Type*} {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

/-- A presentation of the ordered conditions on a family of algebras.
Each ray has one operator and a list of eigenvalues. -/
@[ext] structure OrderedDiagram {I : Type*} (n : I → ℕ) (D : Type*) where
  /-- Sources of the homogeneous generators. -/
  L : ∀ X, D → (S.obj X).Modules
  /-- Homogeneous maps into the algebra. -/
  j : ∀ X m, L X m ⟶ (algebraAt A X).X
  /-- A normalized boundary operator on each ray. -/
  sectionMap : ∀ X, I → (𝟙_ (S.obj X).Modules ⟶ (algebraAt A X).X)
  /-- The ordered list in this normalization. -/
  eigenvalue : ∀ X i, Fin (n i) → Γ(S.obj X, ⊤)
  /-- The homogeneous generators have the prescribed images under pullback. -/
  map_image : ∀ {X Y : C} (f : X ⟶ Y) m,
    imageSubobject (j X m ≫ (algebraAtMap A f).hom) =
      imageSubobject ((pullback (S.map f)).map (j Y m))
  /-- A ray operator and its eigenvalues transform by the same scalar. -/
  map_ray : ∀ {X Y : C} (f : X ⟶ Y) i, ∃ u : Γ(S.obj X, ⊤),
    sectionMap X i ≫ (algebraAtMap A f).hom =
      globalSectionsSmul _ u ≫ ε (pullback (S.map f)) ≫ (pullback (S.map f)).map (sectionMap Y i) ∧
    ∀ r, eigenvalue X i r = (S.map f).appTop (eigenvalue Y i r) * u

namespace OrderedDiagram

variable {A} {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)

/-- A single invertible eigenvalue on the source ray forces the common
comparison scalar of the operator and its whole flag to be invertible. -/
theorem map_ray_unit {X Y : C} (f : X ⟶ Y) (i : I)
    (hu : ∃ r, IsUnit (E.eigenvalue X i r)) :
    ∃ a : Γ(S.obj X, ⊤)ˣ, E.sectionMap X i ≫ (algebraAtMap A f).hom =
      globalSectionsSmul _ ↑a ≫ ε (pullback (S.map f)) ≫ (pullback (S.map f)).map
        (E.sectionMap Y i) ∧
      ∀ r, E.eigenvalue X i r = (S.map f).appTop (E.eigenvalue Y i r) * ↑a := by
  obtain ⟨a, ha, he⟩ := E.map_ray f i
  obtain ⟨r, hr⟩ := hu
  rw [he r] at hr
  exact ⟨(isUnit_of_mul_isUnit_right hr).unit, ha, he⟩

/-- Conditions on the labelled module at each vertex. -/
@[expose] def property : (A.labelled (RayIndex n) Unit).ObjectProperty where
  prop X := IsOrdered (A := (algebraAt A X.as.unop).X) (E.j X.as.unop) w
    (E.sectionMap X.as.unop) (E.eigenvalue X.as.unop) d

@[simp] theorem property_iff (X : C) (M : RayDiagram n (algebraAt A X).X) :
    (E.property w d).prop (O X) M ↔
      IsOrdered (A := (algebraAt A X).X) (E.j X) w (E.sectionMap X) (E.eigenvalue X) d M := Iff.rfl

instance : (E.property w d).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms X := inferInstanceAs
    (ObjectProperty.IsClosedUnderIsomorphisms
      (IsOrdered (A := (algebraAt A X.as.unop).X) (E.j X.as.unop) w (E.sectionMap X.as.unop)
      (E.eigenvalue X.as.unop) d))

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
