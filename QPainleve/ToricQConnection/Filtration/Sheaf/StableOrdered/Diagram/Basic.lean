/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.BaseChange
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor

/-! # The stable subpseudofunctor over an ordered diagram -/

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

/-- Local diagonal index one and geometric stability imposed in each
groupoid of ordered modules. -/
@[expose] def stableProperty : (A.labelled (RayIndex n) Unit).ObjectProperty where
  prop X := IsStableOrdered (A := (algebraAt A X.as.unop).X) (E.j X.as.unop) w
    (E.sectionMap X.as.unop) (E.eigenvalue X.as.unop) d

@[simp] theorem stableProperty_iff (X : C) (M : RayDiagram n (algebraAt A X).X) :
    (E.stableProperty w d).prop ⟨op X⟩ M ↔
      IsStableOrdered (A := (algebraAt A X).X) (E.j X) w (E.sectionMap X) (E.eigenvalue X) d M :=
  Iff.rfl

instance : (E.stableProperty w d).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms X := inferInstanceAs
    (ObjectProperty.IsClosedUnderIsomorphisms
      (IsStableOrdered (E.j X.as.unop) w (E.sectionMap X.as.unop) (E.eigenvalue X.as.unop) d))

variable [hA : ∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

instance : (E.stableProperty w d).IsClosedUnderMapObj where
  map_obj {X Y M} hM f := by
    let g := f.as.unop
    change (E.stableProperty w d).prop Y ((A.labelledMap (RayIndex n) Unit f).obj M)
    rw [Pseudofunctor.MonoidFamily.labelledMap_eq]
    exact @IsStableOrdered.baseChange _ _ I D _ n _ (algebraAt A X.as.unop).mon _
      (algebraAt A Y.as.unop).mon (S.map g) (algebraAtMap A g).hom
      (algebraAtMap A g).isMonHom_hom (hA g) _ _ _ _ w _ _ _ _ d
      (E.map_image g) (E.map_ray g) M hM

/-- Stable ordered modules and all isomorphisms preserving the integer
steps and the flag steps. -/
@[expose] def stable := (E.stableProperty w d).fullsubcategory

instance (X : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((E.stable w d).obj X) :=
  inferInstanceAs (IsGroupoid (StableOrdered (E.j X.as.unop) w (E.sectionMap X.as.unop)
    (E.eigenvalue X.as.unop) d))

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
