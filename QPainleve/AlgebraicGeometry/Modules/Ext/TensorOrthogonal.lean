/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.Cohomology
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk

/-! # Graded orthogonality from acyclicity of a twist -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.Abelian CategoryTheory.MonoidalCategory DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    (D : InvertibleSheaf X) (M N : X.Modules)

/-- Orthogonality to all shifts of the target is equivalent to vanishing of every
cohomology group after removing the line bundle from both arguments. -/
theorem subsingleton_hom_singleFunctor_shift_iff_of_tensorIso (e : N ≅ D.obj ⊗ M) :
    (∀ n : ℤ, Subsingleton ((singleFunctor _ 0).obj D.obj ⟶
      ((singleFunctor _ 0).obj N)⟦n⟧)) ↔ ∀ i : ℕ, Subsingleton (Cohomology M i) := by
  have he (i : ℕ) : Subsingleton (Ext.{u} D.obj N i) ↔ Subsingleton (Cohomology M i) := by
    obtain ⟨a⟩ := nonempty_extTensorLeftAddEquivCohomology D M i
    exact ((TauCeti.extAddEquivOfIso (Iso.refl D.obj) e i).trans a).toEquiv.subsingleton_congr
  constructor
  · intro h i
    exact (he i).mp (Ext.homEquiv.{w, u}.subsingleton_congr.mpr (h i))
  · intro h n
    by_cases hn : n = 0
    · subst n
      exact (Ext.homEquiv.{w, u} (n := 0)).subsingleton_congr.mp ((he 0).mpr (h 0))
    exact (subsingleton_singleFunctor_shift_iff.{_, _, u, w} _ _).mpr
      (fun i ↦ (he _).mpr (h (i + 1))) n hn

section

variable (M : ℤ → X.Modules) (e : ∀ a b, M a ⊗ M b ≅ M (a + b))

local notation "O" => fun m : ℤ ↦ (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (M m))

include e in
/-- Acyclicity of the difference twist implies graded orthogonality. -/
theorem subsingleton_hom_shift_of_tensor_add {a b : ℤ}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (M b)]
    (h : ∀ q : ℕ, Subsingleton (Cohomology (M (a - b)) q)) (j : ℤ) :
    Subsingleton ((O) b ⟶ ((O) a)⟦j⟧) := by
  let L : InvertibleSheaf X := ⟨M b, inferInstance⟩
  let u : L.obj ⊗ M (a - b) ≅ M a :=
    e b (a - b) ≪≫ eqToIso (congrArg M (by lia : b + (a - b) = a))
  exact (subsingleton_hom_singleFunctor_shift_iff_of_tensorIso L _ _ u.symm).mpr h j

end

end AlgebraicGeometry.Scheme.Modules
