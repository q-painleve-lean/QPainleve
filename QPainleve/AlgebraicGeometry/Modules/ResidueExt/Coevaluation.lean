/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Line
public import QPainleve.AlgebraicGeometry.Modules.Ext.ExceptionalLine
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Boundary

/-! # Coevaluation of a point with respect to a line bundle

When all global functions are constant and the structure sheaf has no
higher cohomology, each line bundle is exceptional. At a regular rational
point the projection to its envelope is a single shift of the line.
-/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
    {p : X} [IsRegularLocalRing (X.presheaf.stalk p)]
    (D : InvertibleSheaf X)
    (h₀ : Function.Bijective (baseRingToGlobalSections k X))
    (hH : ∀ i : ℕ, Subsingleton (Cohomology (𝟙_ X.Modules) (i + 1)))

local notation "R" => (X.presheaf.stalk p)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))
local notation "B" => (Functor.obj F D.obj)
local notation "C" => (DerivedCategory X.Modules)
local notation "L" => ObjectProperty.triangEnvelope (ObjectProperty.singleton B)

include h₀ hH

/-- At a regular rational point the coevaluation exists with a single
copy of the line in the local dimension. -/
theorem exists_coevaluation_skyscraperResidueField
    {n : ℕ} (hd : ringKrullDim R = n) (hr : (X ↘ Spec (.of k)).residueDegree p = 1) :
    ∃ (A : C) (π : A ⟶ P) (δ : P ⟶ (B)⟦(n : ℤ)⟧) (w : (B)⟦(n : ℤ)⟧ ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk π δ w ∈ distTriang _ ∧ (L).leftOrthogonal A ∧ δ ≠ 0 := by
  obtain ⟨-, hdim, hv⟩ :=
    finite_and_finrank_eq_one_and_subsingleton_hom_shift_of_invertible hd hr D
  exact exists_coevaluation_to_shift (subsingleton_hom_singleFunctor_shift D hH)
    (bijective_algebraMap_end_singleFunctor D h₀).surjective hv hdim

/-- On a surface, an arbitrary coevaluation of a point rotates back to
a triangle with first term the line shifted by one. The arrow into
the point stays fixed and the boundary is nonzero. -/
theorem exists_distinguished_skyscraperResidueField_of_leftOrthogonal
    (hd : ringKrullDim R = 2) (hr : (X ↘ Spec (.of k)).residueDegree p = 1)
    {A Y : C} {π : A ⟶ P} {δ : P ⟶ Y} {w : Y ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk π δ w ∈ distTriang _)
    (hA : (L).leftOrthogonal A) (hY : (L) Y) :
    ∃ (i : (B)⟦(1 : ℤ)⟧ ⟶ A) (f : P ⟶ (B)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧),
      Triangle.mk i π f ∈ distTriang _ ∧ f ≠ 0 := by
  obtain ⟨-, hdim, hv⟩ :=
    finite_and_finrank_eq_one_and_subsingleton_hom_shift_of_invertible (n := 2)
      (by simpa using hd) hr D
  exact exists_distinguished_mk_of_leftOrthogonal_of_finrank_eq_one
    (subsingleton_hom_singleFunctor_shift D hH)
    (bijective_algebraMap_end_singleFunctor D h₀).surjective hT hA hY hv hdim
    ((shiftFunctorAdd' _ (1 : ℤ) 1 2 (by decide)).app B)

end AlgebraicGeometry.Scheme.Modules
