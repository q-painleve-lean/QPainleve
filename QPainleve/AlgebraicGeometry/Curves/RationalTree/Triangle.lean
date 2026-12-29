/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Evaluation
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.CartierShift
import QPainleve.AlgebraicGeometry.Curves.RationalTree.HigherCohomology
import QPainleve.AlgebraicGeometry.Modules.Ext.Cohomology
import QPainleve.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-! # Concentration and dimension on a rational tree -/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.HomShift
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
  [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
  {L : InvertibleSheaf X} {I : X.IdealSheafData} {d : ℕ} {p : X}
  (h : HasNonnegativeTreeDegree k L I d) (D : InvertibleSheaf X)

local notation "R" => (X.presheaf.stalk p)
local notation "M" => (L.obj ⊗ I.pushforwardSubscheme)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))
local notation "B" => (Functor.obj F D.obj)
local notation "Q" => (Functor.obj F (D.obj ⊗ M))

include h

omit [IsLocallyNoetherian X] in
/-- Morphisms from the untwisted line to its twist by the tree sheaf
are concentrated in degree zero and have dimension one plus the total degree. -/
theorem hom_single_tensor_tree :
    Module.Finite k (B ⟶ Q) ∧ Module.finrank k (B ⟶ Q) = d + 1 ∧
    ∀ j : ℤ, j ≠ 0 → Subsingleton (B ⟶ (Q)⟦j⟧) := by
  let e := (tensorWithSectionEquiv k D.obj M).trans
    ((F).homLinearEquiv k D.obj (D.obj ⊗ M))
  have hdim := h.finrank_cohomology_zero
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at hdim
  have := Module.finite_of_finrank_eq_succ hdim
  refine ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans hdim, ?_⟩
  apply (subsingleton_singleFunctor_shift_iff.{_, _, u, v} _ _).mpr
  intro i
  have := h.subsingleton_cohomology_succ i
  obtain ⟨e⟩ := nonempty_extTensorLeftAddEquivCohomology D M (i + 1)
  exact e.injective.subsingleton

/-- For a nonzero boundary at a regular rational point of a surface,
testing the middle object against the twisted tree sheaf leaves only
degree one, of dimension one plus the total tree degree. -/
theorem hom_shift_of_distTriang_of_ne_zero
    [IsRegularLocalRing R] (hd : ringKrullDim R = 2)
    (hp : IsClosed {p}) (hr : (X ↘ Spec (.of k)).residueDegree p = 1)
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    {A : DerivedCategory X.Modules} {i : (B)⟦(1 : ℤ)⟧ ⟶ A} {π : A ⟶ P}
    {δ : P ⟶ (B)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i π δ ∈ distTriang _) (hδ : δ ≠ 0) :
    Module.Finite k (A ⟶ (Q)⟦(1 : ℤ)⟧) ∧
    Module.finrank k (A ⟶ (Q)⟦(1 : ℤ)⟧) = d + 1 ∧
    ∀ j : ℤ, j ≠ 1 → Subsingleton (A ⟶ (Q)⟦j⟧) := by
  have he := (h.surjective_evaluation_and_finrank_of_ne_zero D hd hp hr hδ).1
  obtain ⟨hB, hb, hv⟩ := h.hom_single_tensor_tree D
  have hκ : Module.finrank k (IsLocalRing.ResidueField R) = 1 :=
    (X.residueDegree_over_eq_finrank (k := k) p).symm.trans hr
  have := Module.finite_of_finrank_eq_succ hκ
  obtain ⟨hP, hdim, hw⟩ :=
    hom_shift_skyscraperResidueField_cartier (k := k) (n := 1) hp hd hI L.obj D.obj
      ((nonempty_linearEquiv_stalk_of_isInvertible L.obj p).map LinearEquiv.symm)
      ((nonempty_linearEquiv_stalk_of_isInvertible D.obj p).map LinearEquiv.symm)
  obtain ⟨hf, ha⟩ := finite_and_finrank_add_finrank_range (K := k) hT (hv (-1) (by decide))
  refine ⟨hf, ?_, subsingleton_hom_shift hT hv hw he⟩
  rw [LinearMap.range_eq_top.mpr he, finrank_top, hb, add_comm] at ha
  change Module.finrank k (P ⟶ (Q)⟦(1 : ℤ)⟧) = Module.finrank k (P ⟶ (Q)⟦(2 : ℤ)⟧) at hdim
  rw [hdim] at ha
  exact Nat.add_left_cancel ha

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree
