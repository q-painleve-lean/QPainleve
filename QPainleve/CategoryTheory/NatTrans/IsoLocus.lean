/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.NatTrans.IsoLocus
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

/-! # Simultaneous isomorphism loci of natural transformations -/

public section

open CategoryTheory Limits ZeroObject

namespace CategoryTheory.NatTrans

variable {C I : Type*} [Category* C] {D : I → Type*} [∀ i, Category* (D i)]
  {F G : ∀ i, C ⥤ D i} (τ : ∀ i, F i ⟶ G i)

/-- The objects where every comparison map is an isomorphism. -/
def commonIsoLocus : ObjectProperty C := ⨅ i, (τ i).isoLocus

/-- Test the comparison conditions one at a time. -/
theorem commonIsoLocus_iff (X : C) :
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

end CategoryTheory.NatTrans
