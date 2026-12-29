/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.NatTrans.IsoLocus
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-! # Simultaneous isomorphism loci of natural transformations -/

public section

open CategoryTheory Limits ZeroObject

namespace CategoryTheory.NatTrans

section

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
  (τ : F ⟶ G) (K : Type*) [Category* K]

instance [PreservesLimitsOfShape K F] [PreservesLimitsOfShape K G] :
    τ.isoLocus.IsClosedUnderLimitsOfShape K where
  limitsOfShape_le X h := by
    obtain ⟨p⟩ := h
    have := preservesLimitsOfShape_of_equiv (opOpEquivalence K).symm F
    have := preservesLimitsOfShape_of_equiv (opOpEquivalence K).symm G
    have := preservesColimit_op p.diag.op F
    have := preservesColimit_op p.diag.op G
    rw [isoLocus_iff]
    apply (isIso_op_iff (τ.app X)).mp
    refine TauCeti.isIso_app_coconePt_of_forall_isIso_app (NatTrans.op τ) p.isLimit.op ?_
    exact fun j ↦ (isIso_op_iff _).mpr ((τ.isoLocus_iff _).mp (p.prop_diag_obj j.unop))

instance [PreservesColimitsOfShape K F] [PreservesColimitsOfShape K G] :
    τ.isoLocus.IsClosedUnderColimitsOfShape K where
  colimitsOfShape_le X h := by
    obtain ⟨p⟩ := h
    rw [isoLocus_iff]
    exact TauCeti.isIso_app_coconePt_of_forall_isIso_app τ p.isColimit fun j ↦
      (τ.isoLocus_iff _).mp (p.prop_diag_obj j)

end

variable {C I : Type*} [Category* C] {D : I → Type*} [∀ i, Category* (D i)]
  {F G : ∀ i, C ⥤ D i} (τ : ∀ i, F i ⟶ G i)

/-- The objects where every comparison map is an isomorphism. -/
def commonIsoLocus : ObjectProperty C := ⨅ i, (τ i).isoLocus

/-- Test the comparison conditions one at a time. -/
@[simp] theorem commonIsoLocus_iff (X : C) :
    commonIsoLocus τ X ↔ ∀ i, IsIso ((τ i).app X) := by
  simp [commonIsoLocus]

instance : (commonIsoLocus τ).IsStableUnderRetracts := by
  unfold commonIsoLocus
  infer_instance

instance [HasZeroObject C] [HasZeroMorphisms C] [∀ i, HasZeroMorphisms (D i)]
    [∀ i, (F i).PreservesZeroMorphisms] [∀ i, (G i).PreservesZeroMorphisms] :
    (commonIsoLocus τ).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (commonIsoLocus_iff _ _).mpr fun i ↦
    ((F i).map_isZero (isZero_zero _)).isIso ((G i).map_isZero (isZero_zero _)) _⟩

instance (K : Type*) [Category* K]
    [∀ i, PreservesLimitsOfShape K (F i)] [∀ i, PreservesLimitsOfShape K (G i)] :
    (commonIsoLocus τ).IsClosedUnderLimitsOfShape K := by
  unfold commonIsoLocus
  infer_instance

instance (K : Type*) [Category* K]
    [∀ i, PreservesColimitsOfShape K (F i)] [∀ i, PreservesColimitsOfShape K (G i)] :
    (commonIsoLocus τ).IsClosedUnderColimitsOfShape K := by
  unfold commonIsoLocus
  infer_instance

instance [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteLimits (G i)] :
    (commonIsoLocus τ).IsClosedUnderFiniteLimits where

instance [∀ i, PreservesFiniteColimits (F i)] [∀ i, PreservesFiniteColimits (G i)] :
    (commonIsoLocus τ).IsClosedUnderFiniteColimits where

instance (priority := 100) [HasZeroObject C] [∀ i, PreservesFiniteLimits (F i)]
    [∀ i, PreservesFiniteLimits (G i)] : (commonIsoLocus τ).ContainsZero where
  exists_zero := ⟨0, isZero_zero _,
    (commonIsoLocus τ).prop_of_isTerminal _ (isZero_zero _).isTerminal⟩

instance [HasZeroMorphisms C] [∀ i, PreservesLimitsOfShape WalkingParallelPair (F i)]
    [∀ i, PreservesLimitsOfShape WalkingParallelPair (G i)] :
    (commonIsoLocus τ).IsClosedUnderKernels :=
  ObjectProperty.isClosedUnderKernels_of_isClosedUnderLimitsOfShape _

instance [HasZeroMorphisms C] [∀ i, PreservesColimitsOfShape WalkingParallelPair (F i)]
    [∀ i, PreservesColimitsOfShape WalkingParallelPair (G i)] :
    (commonIsoLocus τ).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact (commonIsoLocus τ).prop_of_isColimit hk (by rintro (_ | _) <;> assumption)

end CategoryTheory.NatTrans
