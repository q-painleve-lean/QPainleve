/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.FactorThru
public import TauCeti.AlgebraicGeometry.ResidueField
import Mathlib.Algebra.Category.Ring.EqualizerPushout

/-! # Testing membership in a scheme subobject at a residue field -/

public section

open AlgebraicGeometry

universe u

namespace CategoryTheory.Subobject

/-- A point lies in the image of a scheme subobject exactly when its residue
field point factors through the subobject. -/
theorem mem_range_arrow_iff_factors_fromSpecResidueField {X : Scheme.{u}}
    (S : Subobject X) (x : X) :
    x ∈ Set.range S.arrow ↔ S.Factors (X.fromSpecResidueField x) := by
  rw [factors_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    have : Mono (Spec.map (S.arrow.residueFieldMap y)) := by
      exact mono_of_mono_fac (S.arrow.SpecMap_residueFieldMap_fromSpecResidueField y)
    have : Epi (S.arrow.residueFieldMap y) := by
      rw [← op_mono_iff, ← Scheme.Spec.mono_map_iff_mono]
      exact this
    have : IsIso (S.arrow.residueFieldMap y) := by
      apply isIso_of_regularMono_of_epi _ (CommRingCat.regularMonoOfFaithfullyFlat _ ?_)
      algebraize [(S.arrow.residueFieldMap y).hom]
      exact Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact S.arrow.exists_comp_eq_fromSpecResidueField hy
  · rintro ⟨g, hg⟩
    refine ⟨g default, ?_⟩
    exact (congrArg (fun f : Spec (X.residueField x) ⟶ X ↦ f default) hg).trans
      (X.fromSpecResidueField_apply x _)

end CategoryTheory.Subobject
