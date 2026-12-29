/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.MayerVietoris
public import QPainleve.AlgebraicGeometry.Modules.Ext.LineBundle
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology

/-! # Higher cohomology and derived morphisms on a rational tree -/

public section

open CategoryTheory MonoidalCategory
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
      let S := (mayerVietoris I J).map (tensorLeft L.obj)
      have hs : S.ShortExact := shortExact_map_tensorLeft L.obj (shortExact_mayerVietoris I J)
      have hm : Subsingleton (Cohomology S.X₂ (n + 2)) :=
        (cohomologyTensorBiprodLinearEquiv k L.obj I.pushforwardSubscheme
          J.pushforwardSubscheme _).injective.subsingleton
      have : IsFinite ((I ⊔ J).subschemeι ≫ X ↘ Spec (.of k)) := by
        rw [comp_over]
        infer_instance
      have hp : Subsingleton (Cohomology S.X₃ (n + 1)) :=
        subsingleton_cohomology_succ_tensor_pushforwardSubscheme k (I ⊔ J)
          ((InvertibleSheaf.toFixedRankOne X).obj L) n
      exact subsingleton_cohomology_X₁ hs (n + 1) (n + 2) rfl hp hm

/-- Package the dimension and higher vanishing for the tree restriction. -/
theorem hasCohomologyInDegreeZero (h : HasNonnegativeTreeDegree k L I d) :
    HasCohomologyInDegreeZero k (L.obj ⊗ I.pushforwardSubscheme) (d + 1) :=
  ⟨Module.finite_of_finrank_eq_succ h.finrank_cohomology_zero,
    h.finrank_cohomology_zero, h.subsingleton_cohomology_succ⟩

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
theorem finite_and_finrank_hom_and_subsingleton_hom_shift :
    Module.Finite k (B ⟶ Q) ∧ Module.finrank k (B ⟶ Q) = d + 1 ∧
    ∀ j : ℤ, j ≠ 0 → Subsingleton (B ⟶ (Q)⟦j⟧) := by
  have H := h.hasCohomologyInDegreeZero.hasHomInDegreeZero D
  exact ⟨H.finite, H.finrank, H.vanishing⟩

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree
