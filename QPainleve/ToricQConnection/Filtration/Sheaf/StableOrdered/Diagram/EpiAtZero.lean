/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Inclusion
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Basic
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Frame

/-! # Stable ordered diagrams with epic zero diagonal

Surjectivity of the simultaneous quotient at zero is preserved by arbitrary
pullback. This gives a full subpseudofunctor of stable ordered diagrams.
-/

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

-- The component functor equality below requires the same source category on both sides.
/-- Stability and simultaneous lifting at zero in each fibre. -/
@[expose] def stableEpiAtZeroProperty : (A.labelled (RayIndex n) Unit).ObjectProperty where
  prop X := StableOrdered.epiAtZero (A := (algebraAt A X.as.unop).X) (E.j X.as.unop) w
    (E.sectionMap X.as.unop) (E.eigenvalue X.as.unop) d

local notation "P₀" => E.stableEpiAtZeroProperty w d

/-- At each vertex the property is the one used for framing by the common line. -/
@[simp] theorem stableEpiAtZeroProperty_iff (X : C) (M : RayDiagram n (algebraAt A X).X) :
    (P₀).prop ⟨op X⟩ M ↔
      StableOrdered.epiAtZero (E.j X) w (E.sectionMap X) (E.eigenvalue X) d M := Iff.rfl

instance : (P₀).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms X := inferInstanceAs
    (ObjectProperty.IsClosedUnderIsomorphisms (StableOrdered.epiAtZero
      (E.j X.as.unop) w (E.sectionMap X.as.unop) (E.eigenvalue X.as.unop) d))

/-- The stronger fibre condition implies the weaker one. -/
theorem stableEpiAtZeroProperty_le_stableProperty (X : LocallyDiscrete Cᵒᵖ) :
    (E.stableEpiAtZeroProperty w d).prop X ≤ (E.stableProperty w d).prop X :=
  fun _ h ↦ (StableOrdered.epiAtZero_iff.mp h).1

variable [∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

instance : (P₀).IsClosedUnderMapObj where
  map_obj {X Y M} hM f := by
    obtain ⟨hs, he⟩ := StableOrdered.epiAtZero_iff.mp hM
    refine StableOrdered.epiAtZero_iff.mpr ⟨(E.stableProperty w d).map_obj hs f, ?_⟩
    refine (congrArg (fun Z ↦ Epi (Subobject.quotientDiagonal Z)) ?_).mpr
      (epi_quotientDiagonal_pulled
        (fun i ↦ filtration (A := (algebraAt A X.as.unop).X) M i 0) (S.map f.as.unop))
    funext i
    exact (filtration_def (A := (algebraAt A Y.as.unop).X) _ i 0).trans
      ((pulled_eq_imageSubobject (S.map f.as.unop) _).symm.trans
        (congrArg (pulled (S.map f.as.unop))
          (filtration_def (A := (algebraAt A X.as.unop).X) M i 0).symm))

/-- The full inclusion forgetting surjectivity of the zero diagonal. -/
abbrev stableEpiAtZeroToStable : (P₀).fullsubcategory ⟶ E.stable w d :=
  Pseudofunctor.ObjectProperty.ιOfLE
    (P := E.stableEpiAtZeroProperty w d) (Q := E.stableProperty w d)
    (E.stableEpiAtZeroProperty_le_stableProperty w d)

/-- At each vertex this is the component of `StableOrdered.forgetEpiAtZero`. -/
theorem stableEpiAtZeroToStable_app_toFunctor (X : C) :
    ((E.stableEpiAtZeroToStable w d).app ⟨op X⟩).toFunctor =
      StableOrdered.forgetEpiAtZero (A := (algebraAt A X).X) (j := E.j X) (w := w)
        (b := E.sectionMap X) (t := E.eigenvalue X) (d := d) :=
  Pseudofunctor.ObjectProperty.ιOfLE_app_toFunctor
    (P := E.stableEpiAtZeroProperty w d) (Q := E.stableProperty w d)
      (E.stableEpiAtZeroProperty_le_stableProperty w d) _

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
