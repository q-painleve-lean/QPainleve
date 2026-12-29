/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Middle
public import QPainleve.LinearAlgebra.Exact.QuotRange
import TauCeti.Algebra.Exact.Basic

/-! # Lifts of compatible pairs and the split case -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]

section

variable (T : Triangle C) (R : Type*) [Ring R] [Linear R C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]

variable [HasZeroObject C] [Pretriangulated C] {U : Triangle C}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _)
    (ho : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₃, g = 0)

variable (hz : ∀ g : T.obj₁ ⟶ U.obj₃, g = 0)

/-- Two maps of middle terms have equal outer components precisely when
their difference is represented by a unique class in the cokernel of the
preceding connecting relation. This formulation involves no origin in a
fibre of the map on components. -/
theorem inducedEnds_eq_iff_existsUnique (x y : T.obj₂ ⟶ U.obj₂) :
    inducedEnds T R hT hU ho hz x = inducedEnds T R hT hU ho hz y ↔
      ∃! q : (T.obj₃ ⟶ U.obj₁) ⧸ LinearMap.range (connectingRelation T R U),
        ∀ a : T.obj₃ ⟶ U.obj₁, Submodule.Quotient.mk a = q →
          x = y + T.mor₂ ≫ a ≫ U.mor₁ := by
  rw [Function.Exact.eq_iff_existsUnique_quotRange
    (exact_connectingRelation_throughEnds T R hT hU ho)
    (exact_throughEnds_inducedEnds T R hT hU ho hz)]
  apply existsUnique_congr
  intro q
  refine ⟨?_, ?_⟩
  · intro h a ha
    subst q
    simpa using h
  · intro h
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simpa using h a rfl

end

variable (T : Triangle C) (R : Type*) [Semiring R] [Linear R C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]

variable [HasZeroObject C] [Pretriangulated C] {U : Triangle C}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _)
    (ho : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₃, g = 0)

include hT hU ho in
/-- Uniqueness of lifts is equivalent to surjectivity one degree earlier. -/
theorem injective_outerComponents_iff_surjective_connectingRelation :
    Function.Injective (outerComponents T R U) ↔
      Function.Surjective (connectingRelation T R U) := by
  have hi := exact_crossMap_outerComponents T R hT hU ho
  have hs := exact_connectingRelation_crossMap T R hT hU ho
  exact (Function.Exact.surjective_iff_injective (g := (crossMap T R hT hU).toAddMonoidHom)
    (h := (outerComponents T R U).toAddMonoidHom) hs hi).symm

include hT hU in
/-- If both triangles split, all pairs lift. -/
theorem surjective_outerComponents_of_split (h : T.mor₃ = 0) (h' : U.mor₃ = 0) :
    Function.Surjective (outerComponents T R U) := by
  intro p
  apply (exact_outerComponents_connectingDifference T R hT hU p).mp
  simp [h, h']

/-- For split triangles the complete module of cross terms survives. -/
theorem injective_crossMap_of_split (h : T.mor₃ = 0) (h' : U.mor₃ = 0) :
    Function.Injective (crossMap T R hT hU) := by
  have := T.epi₂ hT h
  have := U.mono₁ hU h'
  intro f g e
  apply (cancel_mono U.mor₁).mp
  apply (cancel_epi T.mor₂).mp
  simpa using congrArg (fun u : T ⟶ U ↦ u.hom₂) e

end CategoryTheory.Pretriangulated.Triangle
