/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.AlgebraicGeometry.Scheme.ClosedPoint
import QPainleve.AlgebraicGeometry.Modules.Ext.LineBundle
public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Evaluation
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Cartier.Shift
import QPainleve.AlgebraicGeometry.Curves.RationalTree.HigherCohomology
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme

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

/-- For a nonzero boundary at a regular rational point of a surface,
testing the middle object against the twisted tree sheaf leaves only
degree one, of dimension one plus the total tree degree. -/
theorem finite_and_finrank_hom_shift_one_and_subsingleton_of_distTriang_of_ne_zero
    [IsRegularLocalRing R] (hd : ringKrullDim R = 2)
    (hr : (X ↘ Spec (.of k)).residueDegree p = 1)
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    {A : DerivedCategory X.Modules} {i : (B)⟦(1 : ℤ)⟧ ⟶ A} {π : A ⟶ P}
    {δ : P ⟶ (B)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i π δ ∈ distTriang _) (hδ : δ ≠ 0) :
    Module.Finite k (A ⟶ (Q)⟦(1 : ℤ)⟧) ∧
    Module.finrank k (A ⟶ (Q)⟦(1 : ℤ)⟧) = d + 1 ∧
    ∀ j : ℤ, j ≠ 1 → Subsingleton (A ⟶ (Q)⟦j⟧) := by
  have hp := (X ↘ Spec (.of k)).isClosed_singleton_of_residueDegree_eq_one hr
  have he := (h.surjective_evaluation_and_finrank_of_ne_zero D hd hr hδ).1
  have H := h.hasCohomologyInDegreeZero.hasHomInDegreeZero D
  have := H.finite
  have hκ : Module.finrank k (IsLocalRing.ResidueField R) = 1 :=
    (X.residueDegree_over_eq_finrank (k := k) p).symm.trans hr
  have := Module.finite_of_finrank_eq_succ hκ
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible D.obj p
  obtain ⟨f⟩ := I.nonempty_linearEquiv_stalk_tensor_pushforwardSubscheme L.obj p
    ((nonempty_linearEquiv_stalk_of_isInvertible L.obj p).map LinearEquiv.symm)
  obtain ⟨x, hx, hxI⟩ : ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x} := by
    by_cases h : p ∈ I.support
    · exact hI h
    · rw [I.mem_support_iff_stalkIdeal_ne_top, not_not] at h
      exact ⟨1, by simp, by simp [h]⟩
  rw [hxI] at f
  obtain ⟨hP, hdim, hw⟩ :=
    finite_and_finrank_eq_and_subsingleton_hom_shift_of_stalkEquiv_quotSpanSingleton
      (k := k) (n := 1) hp hd hx (D.obj ⊗ M)
      ((tensorStalkEquivOfLeft p D.obj M e.symm).trans f)
  obtain ⟨hf, ha⟩ := finite_and_finrank_add_finrank_range (K := k) hT (H.vanishing (-1) (by decide))
  refine ⟨hf, ?_, subsingleton_hom_shift hT H.vanishing hw he⟩
  rw [LinearMap.range_eq_top.mpr he, finrank_top, H.finrank, add_comm] at ha
  change Module.finrank k (P ⟶ (Q)⟦(1 : ℤ)⟧) = Module.finrank k (P ⟶ (Q)⟦(2 : ℤ)⟧) at hdim
  rw [hdim] at ha
  exact Nat.add_left_cancel ha

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree
