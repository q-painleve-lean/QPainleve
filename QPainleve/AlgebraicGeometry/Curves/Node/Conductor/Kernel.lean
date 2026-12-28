/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Conductor.Isomorphism
public import QPainleve.AlgebraicGeometry.LineBundle.PicardKernel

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

/-- An isomorphism of curves lifts to the blowups of their singular loci. -/
theorem singularLocusBlowupCommSq :
    CommSq (X.singularLocus k).blowupToBase
      (Scheme.singularLocusBlowupIso (R := k) e (comp_over _ _)).hom e.hom
      (Y.singularLocus k).blowupToBase :=
  ⟨(Scheme.singularLocusBlowupIso_hom_blowupToBase (R := k) e (comp_over _ _)).symm⟩

/-- Pullback along a curve isomorphism as a homomorphism of the Picard kernels
of the singular-locus blowups. -/
abbrev nodalPicardKernelPullback : Y.nodalPicardKernel k →* X.nodalPicardKernel k :=
  (e.singularLocusBlowupCommSq (k := k)).picardKernelPullback

@[simp] theorem nodalPicardKernelPullback_refl (a : X.nodalPicardKernel k) :
    letI : (Iso.refl X).hom.IsOver (Spec (.of k)) := by
      rw [Iso.refl_hom]
      infer_instance
    (Iso.refl X).nodalPicardKernelPullback (k := k) a = a := by
  apply Subtype.ext
  rw [CommSq.coe_picardKernelPullback, Iso.refl_hom, LineBundleClass.pullback_id]

@[simp] theorem nodalPicardKernelPullback_trans {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [Flat (Z ↘ Spec (.of k))] [LocallyOfFinitePresentation (Z ↘ Spec (.of k))]
    [PureRelativeDimension 1 (Z ↘ Spec (.of k))] (g : Y ≅ Z) [g.hom.IsOver (Spec (.of k))]
    (a : Z.nodalPicardKernel k) :
    letI : (e ≪≫ g).hom.IsOver (Spec (.of k)) :=
      inferInstanceAs ((e.hom ≫ g.hom).IsOver (Spec (.of k)))
    (e ≪≫ g).nodalPicardKernelPullback (k := k) a =
      e.nodalPicardKernelPullback (g.nodalPicardKernelPullback a) := by
  apply Subtype.ext
  simp only [CommSq.coe_picardKernelPullback, Iso.trans_hom, LineBundleClass.pullback_comp]

end CategoryTheory.Iso
