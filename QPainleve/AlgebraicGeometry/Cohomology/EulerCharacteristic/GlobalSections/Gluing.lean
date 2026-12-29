/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.GlobalSections.Derived
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Gluing
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Gluing

/-! # The Euler characteristic of a diagram with a gluing fibre -/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent TauCeti.AlgebraicGeometry.Scheme.Modules
open LinearMap Submodule

universe u v₁ v₂ v₃

namespace CategoryTheory

variable {J : Type*} [Category* J] {k : Type u} [Field k]
    [HasDerivedCategory.{v₁} (J ⥤ ModuleCat.{u} k)] [HasDerivedCategory.{v₂} (ModuleCat.{u} k)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [HasDerivedCategory.{v₃} X.Modules] {K : DerivedCategory X.Modules}

local notation "Steps" A:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map A (p i)))
local notation "Γ" => CategoryTheory.Functor.obj (derivedGlobalSections k X) K

/-- On an ordinary diagram the full diagonal index computes the geometric
Euler characteristic. -/
theorem Functor.derivedLengthEulerChar_eq_diagonalIndex_top (A : J ⥤ ModuleCat.{u} k)
    (hq : ∀ i, Function.Injective (A.map (p i)).hom)
    (hK : DCohBounded X K) (hG : A.IsGluingFiber p (Γ)) :
    derivedLengthEulerChar k K = diagonalIndex (Steps A p) ⊤ := by
  rw [← homologyEulerChar_derivedGlobalSections k hK, hG.homologyEulerChar_eq_index,
    index_gluingDifference_of_injective _ hq, diagonalIndex_top]

end CategoryTheory
