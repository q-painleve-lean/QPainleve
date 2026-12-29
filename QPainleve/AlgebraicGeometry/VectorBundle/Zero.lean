/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-! # The zero sheaf as a vector bundle -/

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Every zero sheaf is a bundle of rank zero. -/
theorem isVectorBundleOfRank_of_isZero {Y : Scheme.{u}} {M : Y.Modules} (h : IsZero M) :
    isVectorBundleOfRank Y 0 M := by
  let F := FiniteLocallyFreeSheaf.FixedRank.free Y 0
  have hz := F.obj.isZero_obj_iff_forall_rank_eq_zero.mpr F.rank_apply
  exact (isVectorBundleOfRank Y 0).prop_of_iso
    (hz.isoZero ≪≫ h.isoZero.symm) F.isVectorBundleOfRank_obj_obj

/-- Rank zero characterizes the zero module, including over a nonreduced base. -/
@[simp] theorem isVectorBundleOfRank_zero {Y : Scheme.{u}} {M : Y.Modules} :
    isVectorBundleOfRank Y 0 M ↔ IsZero M := by
  refine ⟨fun h ↦ ?_, isVectorBundleOfRank_of_isZero⟩
  obtain ⟨hf, hr⟩ := isVectorBundleOfRank_iff.mp h
  exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero ⟨M, hf⟩).mpr
    ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hr)

/-- Over an empty scheme any sheaf satisfies every prescribed bundle rank. -/
@[simp]
theorem isVectorBundleOfRank_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y] {M : Y.Modules} {r : ℕ} :
    isVectorBundleOfRank Y r M := by
  let F := FiniteLocallyFreeSheaf.FixedRank.free Y r
  exact (isVectorBundleOfRank Y r).prop_of_iso
    ((isZero_of_isEmpty F.obj.obj).isoZero ≪≫ (isZero_of_isEmpty M).isoZero.symm)
    F.isVectorBundleOfRank_obj_obj

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-- Duality preserves and reflects the zero bundle. -/
@[simp↓] theorem isZero_dual_obj_iff {X : _root_.AlgebraicGeometry.Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) :
    IsZero E.dual.obj ↔ IsZero E.obj := by
  rw [E.dual.isZero_obj_iff_forall_rank_eq_zero, E.isZero_obj_iff_forall_rank_eq_zero, rank_dual]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
