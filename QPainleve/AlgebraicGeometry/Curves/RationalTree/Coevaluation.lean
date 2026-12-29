/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Coevaluation
public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Triangle

/-! # The rational tree test for an arbitrary coevaluation of a point -/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
    {p : X} [IsRegularLocalRing (X.presheaf.stalk p)]
    {N : InvertibleSheaf X} {I : X.IdealSheafData} {d : ℕ}
    (hN : HasNonnegativeTreeDegree k N I d) (D : InvertibleSheaf X)
    (h₀ : Function.Surjective (baseRingToGlobalSections k X))
    (hH : ∀ i : ℕ, Subsingleton (Cohomology (𝟙_ X.Modules) (i + 1)))

local notation "R" => (X.presheaf.stalk p)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))
local notation "B" => (Functor.obj F D.obj)
local notation "C" => (DerivedCategory X.Modules)
local notation "L" => ObjectProperty.triangEnvelope (ObjectProperty.singleton B)
local notation "Q" => Functor.obj F (D.obj ⊗ (N.obj ⊗ I.pushforwardSubscheme))

include hN h₀ hH

/-- The test applies directly to the residual term of any coevaluation
of a regular rational point into the line bundle. No choice of generators
of the point Ext space or trivialization of the last term is needed. -/
theorem finite_and_finrank_hom_shift_one_and_subsingleton_of_coevaluation
    (hd : ringKrullDim R = 2) (hr : (X ↘ Spec (.of k)).residueDegree p = 1)
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    {A Y : C} {π : A ⟶ P} {δ : P ⟶ Y} {w : Y ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk π δ w ∈ distTriang _)
    (hA : (L).leftOrthogonal A) (hY : (L) Y) :
    Module.Finite k (A ⟶ (Q)⟦(1 : ℤ)⟧) ∧
    Module.finrank k (A ⟶ (Q)⟦(1 : ℤ)⟧) = d + 1 ∧
    ∀ j : ℤ, j ≠ 1 → Subsingleton (A ⟶ (Q)⟦j⟧) := by
  obtain ⟨i, f, ht, hf⟩ :=
    exists_distinguished_skyscraperResidueField_of_leftOrthogonal D h₀ hH
      (n := 2) (m := 1) (by simpa using hd) (by decide) hr hT hA hY
  exact hN.finite_and_finrank_hom_shift_one_and_subsingleton_of_distTriang_of_ne_zero
    D hd hr hI ht hf

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree
