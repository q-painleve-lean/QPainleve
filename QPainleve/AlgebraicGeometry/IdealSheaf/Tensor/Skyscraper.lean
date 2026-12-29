/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Annihilator
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper

import QPainleve.AlgebraicGeometry.Modules.Pushforward.Annihilator
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField

/-!
# Ideal action on a residue field sheaf

An ideal acts trivially on the residue field sheaf exactly at points of its vanishing
locus. This tests the underlying set of a closed subscheme even at nonclosed points.
-/

public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- On each affine open the annihilator of the residue field sheaf is the ideal of the
reduced closure of the point. No closedness of the point is required. -/
@[simp] theorem annihilator_sections_skyscraperResidueField
    (p : X) (U : X.affineOpens) :
    Module.annihilator Γ(X, U) Γ(skyscraperResidueField p, U) =
      (X.fromSpecResidueField p).ker.ideal U := by
  obtain ⟨eqv⟩ :=
    Hom.nonempty_pushforward_unit_iso_skyscraperResidueField_of_subsingleton
      (X.fromSpecResidueField p) (default : Spec (X.residueField p))
  rw [fromSpecResidueField_apply] at eqv
  rw [← (sectionsLinearEquiv eqv U).annihilator_eq]
  let W := X.fromSpecResidueField p ⁻¹ᵁ U.val
  have : FaithfulSMul Γ(Spec (X.residueField p), W)
      Γ(Modules.unit (Spec (X.residueField p)), W) :=
    inferInstanceAs (FaithfulSMul Γ(Spec (X.residueField p), W) Γ(Spec (X.residueField p), W))
  exact Hom.annihilator_sections_pushforward_eq_ker _ (Modules.unit _) U

/-- Vanishing of the action of an ideal sheaf on the skyscraper of a residue field
detects membership in the support of the ideal sheaf. -/
@[simp] theorem IdealSheafData.tensorSheafι_skyscraperResidueField_eq_zero_iff
    (I : X.IdealSheafData) (p : X) :
    I.tensorSheafι (skyscraperResidueField p) = 0 ↔ p ∈ I.support := by
  rw [IdealSheafData.tensorSheafι_eq_zero_iff]
  simp_rw [annihilator_sections_skyscraperResidueField]
  rw [← IdealSheafData.le_def, ker_fromSpecResidueField_eq_vanishingIdeal,
    ← IdealSheafData.le_support_iff_le_vanishingIdeal]
  exact ⟨fun h ↦ h (subset_closure (Set.mem_singleton p)),
    fun h ↦ closure_minimal (Set.singleton_subset_iff.mpr h) I.support.isClosed⟩

end AlgebraicGeometry.Scheme
