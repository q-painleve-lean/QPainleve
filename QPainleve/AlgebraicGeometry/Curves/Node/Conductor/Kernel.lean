/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Conductor.Isomorphism

import QPainleve.AlgebraicGeometry.LineBundle.GluingUnit

/-!
# Picard kernel of a curve over a ring

For a nodal curve over a field the blowup of the singular locus is the normalization.
The kernel of Picard pullback to this blowup and its functoriality under isomorphisms
make sense for relative curves, without choosing an orientation or numbering.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

/-- Line bundle classes trivial on the blowup of the singular locus. For a nodal
curve with rational normalization components these are the multidegree-zero classes. -/
abbrev AlgebraicGeometry.Scheme.nodalPicardKernel (k : Type u) [CommRing k] (X : Scheme.{u})
    [X.Over (Spec (.of k))]
    [Flat (X ↘ Spec (.of k))] [LocallyOfFinitePresentation (X ↘ Spec (.of k))]
    [PureRelativeDimension 1 (X ↘ Spec (.of k))] : Subgroup (LineBundleClass X) :=
  (LineBundleClass.pullbackHom (X.singularLocus k).blowupToBase).ker

namespace CategoryTheory.Iso

variable {k : Type u} [CommRing k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] (e : X ≅ Y) [e.hom.IsOver (Spec (.of k))]

variable [Flat (X ↘ Spec (.of k))] [LocallyOfFinitePresentation (X ↘ Spec (.of k))]
  [PureRelativeDimension 1 (X ↘ Spec (.of k))]
  [Flat (Y ↘ Spec (.of k))] [LocallyOfFinitePresentation (Y ↘ Spec (.of k))]
  [PureRelativeDimension 1 (Y ↘ Spec (.of k))]

/-- Pullback along a curve isomorphism as a homomorphism of the Picard kernels
of the singular-locus blowups. -/
def nodalPicardKernelPullback :
    Y.nodalPicardKernel k →* X.nodalPicardKernel k :=
  ((LineBundleClass.pullbackHom e.hom).comp (Subgroup.subtype _)).codRestrict _ fun a ↦ by
    have h := Scheme.singularLocusBlowupIso_hom_blowupToBase (R := k) e (comp_over _ _)
    simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, LineBundleClass.pullbackHom_apply]
      using (CommSq.mk h.symm).pullback_mem_ker_pullbackHom a

/-- The underlying Picard class is the ordinary pullback. -/
@[simp]
theorem coe_nodalPicardKernelPullback (a : Y.nodalPicardKernel k) :
    (e.nodalPicardKernelPullback (k := k) a).val = LineBundleClass.pullback e.hom a.val := by
  simp only [nodalPicardKernelPullback, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, LineBundleClass.pullbackHom_apply]

@[simp] theorem nodalPicardKernelPullback_refl (a : X.nodalPicardKernel k) :
    letI : (Iso.refl X).hom.IsOver (Spec (.of k)) := by
      rw [Iso.refl_hom]
      infer_instance
    (Iso.refl X).nodalPicardKernelPullback (k := k) a = a := by
  apply Subtype.ext
  rw [coe_nodalPicardKernelPullback, Iso.refl_hom, LineBundleClass.pullback_id]

@[simp] theorem nodalPicardKernelPullback_trans {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [Flat (Z ↘ Spec (.of k))] [LocallyOfFinitePresentation (Z ↘ Spec (.of k))]
    [PureRelativeDimension 1 (Z ↘ Spec (.of k))] (g : Y ≅ Z) [g.hom.IsOver (Spec (.of k))]
    (a : Z.nodalPicardKernel k) :
    letI : (e ≪≫ g).hom.IsOver (Spec (.of k)) :=
      inferInstanceAs ((e.hom ≫ g.hom).IsOver (Spec (.of k)))
    (e ≪≫ g).nodalPicardKernelPullback (k := k) a =
      e.nodalPicardKernelPullback (g.nodalPicardKernelPullback a) := by
  apply Subtype.ext
  simp only [coe_nodalPicardKernelPullback, Iso.trans_hom, LineBundleClass.pullback_comp]

end CategoryTheory.Iso
