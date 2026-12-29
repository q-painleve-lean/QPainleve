/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Exact.Basic
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.Triangulated.HomExact
import TauCeti.LinearAlgebra.Exact

/-!
# Degree-one Hom from the middle term of a distinguished triangle

In a triangle `L[1] → A → P → L[2]`, if `Hom(L,Q[-1])` vanishes then `Hom(A,Q[1])`
is an extension of the kernel of the boundary on `Hom(L,Q)` by `Hom(P,Q[1])`.
This gives a rank formula even when the boundary is not surjective.

In the toric q-connection construction (§5.1), for the triangle `L[1] → A → P → L[2]`
of an interior point `P`, take `L = O(-δ)` and test against a twisted exceptional sheaf `Q`.
The last arrow induces the evaluation
from sections of `Q(δ)` to `Ext²(P,Q)`. We isolate the consequences of the geometric
inputs (concentration, surjectivity of evaluation, and equal point Ext dimensions).
The argument uses no splitting of the resulting extension in degree one.
-/

public section

open CategoryTheory Limits Pretriangulated Module

namespace CategoryTheory.Pretriangulated.HomShift

universe v

variable {C : Type*} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  (k : Type*) [Semiring k] [Linear k C] [(shiftFunctor C (1 : ℤ)).Linear k]
  {L A P : C} (Q : C) (δ : P ⟶ L⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧)

local notation "S" => shiftFunctor C (1 : ℤ)

/-- Precomposition by the boundary on twice-shifted sections, landing in degree two. -/
noncomputable def evaluation : (L ⟶ Q) →ₗ[k] (P ⟶ Q⟦(2 : ℤ)⟧) :=
  (Linear.rightComp k P ((shiftFunctorAdd' C (1 : ℤ) 1 2 rfl).app Q).inv).comp <|
    (Linear.leftComp k _ δ).comp <| ((S).mapLinearMap k).comp ((S).mapLinearMap k)

@[simp] theorem evaluation_apply (s : L ⟶ Q) :
    evaluation k Q δ s = (δ ≫ s⟦1⟧'⟦1⟧') ≫ ((shiftFunctorAdd' C (1 : ℤ) 1 2 rfl).app Q).inv := by
  rfl

/-- Restrict to the first vertex and undo its shift. The image consists
precisely of sections annihilated by evaluation for a distinguished triangle. -/
noncomputable def restriction (i : L⟦(1 : ℤ)⟧ ⟶ A) : (A ⟶ Q⟦(1 : ℤ)⟧) →ₗ[k] (L ⟶ Q) :=
  ((S).homLinearEquiv k L Q).symm.toLinearMap.comp (Linear.leftComp k _ i)

variable {k Q δ} {i : L⟦(1 : ℤ)⟧ ⟶ A}

@[simp] theorem shift_restriction (f : A ⟶ Q⟦(1 : ℤ)⟧) :
    (restriction k Q i f)⟦(1 : ℤ)⟧' = i ≫ f := by
  simp [restriction]

/-- Evaluation commutes with postcomposition in the test object. -/
theorem evaluation_comp {Q' : C} (s : L ⟶ Q) (g : Q ⟶ Q') :
    evaluation k Q' δ (s ≫ g) = evaluation k Q δ s ≫ g⟦(2 : ℤ)⟧' := by
  simp only [evaluation_apply, Functor.map_comp, Category.assoc]
  exact congrArg (fun x ↦ δ ≫ s⟦1⟧'⟦1⟧' ≫ x)
    ((shiftFunctorAdd' C (1 : ℤ) 1 2 rfl).inv.naturality g)

/-- Restriction commutes with postcomposition in the test object. -/
theorem restriction_comp {Q' : C} (f : A ⟶ Q⟦(1 : ℤ)⟧) (g : Q ⟶ Q') :
    restriction k Q' i (f ≫ g⟦1⟧') = restriction k Q i f ≫ g := by
  apply (S).map_injective
  rw [shift_restriction, Functor.map_comp, shift_restriction, Category.assoc]

variable [HasZeroObject C] [Pretriangulated C]
  {p : A ⟶ P} (hT : Triangle.mk i p δ ∈ distTriang C)

include hT in
/-- Surjectivity kills the degree-two contribution from the point. In every
other degree except one both outside terms of the Hom sequence vanish. -/
theorem subsingleton_hom_shift
    (hL : ∀ n : ℤ, n ≠ 0 → Subsingleton (L ⟶ Q⟦n⟧))
    (hP : ∀ n : ℤ, n ≠ 1 → n ≠ 2 → Subsingleton (P ⟶ Q⟦n⟧))
    (he : Function.Surjective (evaluation k Q δ))
    (n : ℤ) (hn : n ≠ 1) : Subsingleton (A ⟶ Q⟦n⟧) := by
  have := hL (n - 1) (by lia)
  have : Subsingleton (L⟦(1 : ℤ)⟧ ⟶ (shiftFunctor C (n - 1) ⋙ S).obj Q) :=
    ((S).map_surjective (X := L) (Y := Q⟦n - 1⟧)).subsingleton
  have : Subsingleton (L⟦(1 : ℤ)⟧ ⟶ Q⟦n⟧) :=
    ((shiftFunctorAdd' C (n - 1) 1 n (by lia)).app Q).homToEquiv.injective.subsingleton
  by_cases hn' : n = 2
  · subst n
    refine Function.Injective.subsingleton (f := fun g : A ⟶ Q⟦(2 : ℤ)⟧ ↦ i ≫ g) ?_
    refine ((Triangle.mk i p δ).mor₁_comp_injective_iff (B := Q⟦(2 : ℤ)⟧) hT).2 ?_
    intro f
    obtain ⟨s, rfl⟩ := he f
    change p ≫ evaluation k Q δ s = 0
    rw [evaluation_apply, ← Category.assoc, ← Category.assoc,
      show p ≫ δ = 0 from comp_distTriang_mor_zero₂₃ _ hT, Limits.zero_comp,
      Limits.zero_comp]
  · have := hP n hn hn'
    exact TauCeti.subsingleton_of_exact (M := P ⟶ Q⟦n⟧) (P := L⟦(1 : ℤ)⟧ ⟶ Q⟦n⟧)
      (Triangle.exact_leftComp hT (Q⟦n⟧))

include hT in
/-- Exactness at the sections of the exceptional sheaf. -/
theorem exact_restriction_evaluation :
    Function.Exact (restriction k Q i) (evaluation k Q δ) := by
  intro s
  rw [evaluation_apply, ← cancel_mono ((shiftFunctorAdd' C (1 : ℤ) 1 2 rfl).app Q).hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp]
  constructor
  · intro hs
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (rot_of_distTriang _ (rot_of_distTriang _ hT))
      (s⟦1⟧'⟦1⟧') hs
    change s⟦1⟧'⟦1⟧' = (-i⟦1⟧') ≫ g at hg
    obtain ⟨f, rfl⟩ := (S).map_surjective (X := A) (Y := Q⟦(1 : ℤ)⟧) g
    refine ⟨-f, (S).map_injective ((S).map_injective ?_)⟩
    rw [shift_restriction, Preadditive.comp_neg, Functor.map_neg, Functor.map_comp]
    exact (hg.trans (Preadditive.neg_comp _ _)).symm
  · rintro ⟨f, rfl⟩
    rw [shift_restriction, Functor.map_comp, ← Category.assoc,
      show δ ≫ i⟦1⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT, zero_comp]

variable (k Q) in
/-- The canonical projection of the degree-one extension to the evaluation kernel. -/
noncomputable def toKernel (hT : Triangle.mk i p δ ∈ distTriang C) :
    (A ⟶ Q⟦(1 : ℤ)⟧) →ₗ[k] LinearMap.ker (evaluation k Q δ) :=
  (restriction k Q i).codRestrict _ fun f ↦
    (exact_restriction_evaluation hT).apply_apply_eq_zero f

@[simp] theorem toKernel_apply (f : A ⟶ Q⟦(1 : ℤ)⟧) :
    ↑(toKernel k Q hT f) = restriction k Q i f := by rfl

/-- The canonical short exact sequence in degree one. Neither surjectivity of
evaluation nor any vanishing for the point is needed here. -/
theorem shortExact_toKernel (hL : Subsingleton (L ⟶ Q⟦(-1 : ℤ)⟧)) :
    Function.Injective (Linear.leftComp k (Q⟦(1 : ℤ)⟧) p) ∧
    Function.Exact (Linear.leftComp k (Q⟦(1 : ℤ)⟧) p) (toKernel k Q hT) ∧
    Function.Surjective (toKernel k Q hT) := by
  refine ⟨(Triangle.mk i p δ).mor₂_comp_injective hT ?_, ?_, ?_⟩
  · intro f
    obtain ⟨g, rfl⟩ := (S).map_surjective (X := L⟦(1 : ℤ)⟧) (Y := Q) f
    have : Subsingleton (L⟦(1 : ℤ)⟧ ⟶ Q) :=
      ((shiftEquiv C (1 : ℤ)).toAdjunction.homEquiv L Q).subsingleton_congr.mpr hL
    rw [Subsingleton.elim g 0, Functor.map_zero]
  · have hex : Function.Exact (Linear.leftComp k (Q⟦(1 : ℤ)⟧) p) (restriction k Q i) :=
      (Triangle.exact_leftComp hT (Q⟦(1 : ℤ)⟧)).comp_injective
        ((S).homLinearEquiv k L Q).symm ((S).homLinearEquiv k L Q).symm.injective (map_zero _)
    exact Function.Exact.codRestrict
      (f := (Linear.leftComp k (Q⟦(1 : ℤ)⟧) p).toAddMonoidHom)
      (g := (restriction k Q i).toAddMonoidHom) hex (LinearMap.ker (evaluation k Q δ))
      (fun f ↦ (toKernel k Q hT f).property)
  · exact Function.Exact.surjective_codRestrict_ker
      (f := (restriction k Q i).toAddMonoidHom) (g := (evaluation k Q δ).toAddMonoidHom)
      (exact_restriction_evaluation hT)

section Dimension

variable {K : Type*} [Ring K] [IsNoetherianRing K] [StrongRankCondition K] [HasRankNullity.{v} K]
  [Linear K C] [(shiftFunctor C (1 : ℤ)).Linear K]
  [Module.Finite K (L ⟶ Q)] [Module.Finite K (P ⟶ Q⟦(1 : ℤ)⟧)]

include hT in
/-- The point contributes its first Ext group and costs the rank of evaluation.
In particular the middle Ext is finite without assuming Hom-finiteness of the category. -/
theorem finite_and_finrank_add_finrank_range (hL : Subsingleton (L ⟶ Q⟦(-1 : ℤ)⟧)) :
    Module.Finite K (A ⟶ Q⟦(1 : ℤ)⟧) ∧
    finrank K (A ⟶ Q⟦(1 : ℤ)⟧) + finrank K (LinearMap.range (evaluation K Q δ)) =
      finrank K (P ⟶ Q⟦(1 : ℤ)⟧) + finrank K (L ⟶ Q) := by
  obtain ⟨hi, hex, hs⟩ := shortExact_toKernel (k := K) hT hL
  have := Module.Finite.of_exact hex hs
  refine ⟨this, ?_⟩
  rw [hex.finrank_eq_add hi hs, add_assoc,
    add_comm _ (finrank K (LinearMap.range (evaluation K Q δ))),
    (evaluation K Q δ).finrank_range_add_finrank_ker]

end Dimension

variable {K : Type*} [Field K] [Linear K C] [(shiftFunctor C (1 : ℤ)).Linear K]
  [Module.Finite K (L ⟶ Q)] [Module.Finite K (P ⟶ Q⟦(1 : ℤ)⟧)]

include hT in
/-- If the degree-one term identifies with the dual of the coefficient space,
that space has dimension the number of sections. Equal point dimensions include
both a point on the chain (one each) and a point off the chain (zero each). -/
theorem finite_and_finrank_eq_of_dual {U : Type*} [AddCommGroup U] [Module K U]
    (e : (A ⟶ Q⟦(1 : ℤ)⟧) ≃ₗ[K] Dual K U)
    (hL : Subsingleton (L ⟶ Q⟦(-1 : ℤ)⟧))
    (he : Function.Surjective (evaluation K Q δ))
    (hP : finrank K (P ⟶ Q⟦(1 : ℤ)⟧) = finrank K (P ⟶ Q⟦(2 : ℤ)⟧)) :
    Module.Finite K U ∧ finrank K U = finrank K (L ⟶ Q) := by
  obtain ⟨hA, h⟩ := finite_and_finrank_add_finrank_range (K := K) hT hL
  rw [LinearMap.range_eq_top.mpr he, finrank_top, hP, add_comm, e.finrank_eq,
    Subspace.dual_finrank_eq] at h
  exact ⟨(Module.finite_dual_iff K).mp (Module.Finite.equiv e), Nat.add_left_cancel h⟩

end CategoryTheory.Pretriangulated.HomShift
