/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.NatTrans.IsoLocus
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

/-! # Simultaneous isomorphisms modulo Serre classes -/

public section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

variable {C I : Type*} [Category* C] {D : I → Type*} [∀ i, Category* (D i)]
  {F G : ∀ i, C ⥤ D i} (τ : ∀ i, F i ⟶ G i)
  [∀ i, Abelian (D i)] (P : ∀ i, ObjectProperty (D i)) [∀ i, (P i).IsSerreClass]

/-- Simultaneous comparison conditions modulo a Serre class in each target. -/
def commonIsoModSerre : ObjectProperty C :=
  commonIsoLocus (fun i ↦ Functor.whiskerRight (τ i) (P i).isoModSerre.Q)

theorem commonIsoModSerre_eq :
    commonIsoModSerre τ P =
      commonIsoLocus (fun i ↦ Functor.whiskerRight (τ i) (P i).isoModSerre.Q) := by rfl

@[simp] theorem commonIsoModSerre_iff (X : C) :
    commonIsoModSerre τ P X ↔ ∀ i, (P i).isoModSerre ((τ i).app X) := by
  simp only [commonIsoModSerre, commonIsoLocus_iff, Functor.whiskerRight_app]
  exact forall_congr' fun i ↦ ObjectProperty.SerreClassLocalization.isIso_map_iff
    (P i).isoModSerre.Q (P i) _

instance : (commonIsoModSerre τ P).IsStableUnderRetracts := by
  unfold commonIsoModSerre
  infer_instance

instance [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteLimits (G i)] :
    (commonIsoModSerre τ P).IsClosedUnderFiniteLimits := by
  have := fun i ↦ ObjectProperty.SerreClassLocalization.preservesFiniteLimits
    (P i).isoModSerre.Q (P i)
  unfold commonIsoModSerre
  infer_instance

instance [∀ i, PreservesFiniteColimits (F i)] [∀ i, PreservesFiniteColimits (G i)] :
    (commonIsoModSerre τ P).IsClosedUnderFiniteColimits := by
  have := fun i ↦ ObjectProperty.SerreClassLocalization.preservesFiniteColimits
    (P i).isoModSerre.Q (P i)
  unfold commonIsoModSerre
  infer_instance

end CategoryTheory.NatTrans
