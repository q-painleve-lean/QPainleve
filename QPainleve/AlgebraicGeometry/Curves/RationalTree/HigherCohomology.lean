/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Basic
public import TauCeti.AlgebraicGeometry.Modules.Linear
import QPainleve.AlgebraicGeometry.Cohomology.CartierPairing
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.MayerVietoris
import QPainleve.AlgebraicGeometry.Modules.Ext.Cohomology
import QPainleve.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-! # Higher cohomology and derived morphisms on a rational tree -/

public section

open CategoryTheory MonoidalCategory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
  {L : InvertibleSheaf X} {I : X.IdealSheafData} {d : ℕ}

/-- A line bundle of nonnegative degree on every component of a rational tree
has no positive cohomology after extension by zero to the ambient scheme. -/
theorem subsingleton_cohomology_succ (h : HasNonnegativeTreeDegree k L I d) (n : ℕ) :
    Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) (n + 1)) := by
  cases n with
  | zero => exact h.subsingleton_cohomology_one
  | succ n =>
    induction h with
    | @line I _ f _ hd =>
      let e := I.cohomologyTensorPushforwardSubschemeEquivTwistingSheaf f L (n + 2)
      exact e.toEquiv.subsingleton_congr.mpr <|
        (Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (by rw [hd]; simp; omega) (Nat.succ_pos _)
    | @union I J _ _ _ _ _ hi hj =>
      have : PreservesLimits (tensorLeft L.obj) :=
        SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
      let S := (mayerVietoris I J).map (tensorLeft L.obj)
      have hs : S.ShortExact := (shortExact_mayerVietoris I J).map_of_exact _
      have hm : Subsingleton (Cohomology S.X₂ (n + 2)) :=
        (cohomologyTensorBiprodLinearEquiv k L.obj I.pushforwardSubscheme
          J.pushforwardSubscheme _).injective.subsingleton
      have hp : Subsingleton (Cohomology S.X₃ (n + 1)) := by
        have := subsingleton_cohomology_succ_of_isAffineHom
          ((I ⊔ J).subscheme ↘ Spec (.of k))
          ((Scheme.Modules.pullback (I ⊔ J).subschemeι).obj L.obj) n
        exact ((I ⊔ J).cohomologyTensorRestrictionEquiv k L _).injective.subsingleton
      exact TauCeti.subsingleton_of_exact (exact_cohomologyδ_cohomologyMap hs (n + 1) (n + 2) rfl)

open CategoryTheory.Abelian DerivedCategory

variable [HasDerivedCategory.{v} X.Modules]
  (h : HasNonnegativeTreeDegree k L I d) (D : InvertibleSheaf X)

local notation "M" => (L.obj ⊗ I.pushforwardSubscheme)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "B" => (Functor.obj F D.obj)
local notation "Q" => (Functor.obj F (D.obj ⊗ M))

include h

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

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree
