/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.PointEvaluation
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology

import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Prod

/-!
# Sections on trees of projective lines

Suppose a closed curve is built from projective lines by successively joining two pieces
along one reduced rational point. A line bundle of nonnegative degree on every component
is globally generated, has vanishing first cohomology and has one more independent section
than its total degree. Restriction to either piece is onto. Attaching a degree-zero tree
leaves the space of sections unchanged.

The gluing hypothesis concerns the scheme-theoretic intersection at each step. This allows
us to work directly with the closed curve and does not require the ambient scheme to be
smooth or projective. In particular it applies to the exceptional chains of multidegree
`(0, …, 0, d - 1)` in §5.1 of the toric roadmap.
-/

public section

open CategoryTheory MonoidalCategory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules LineBundleClass

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))]
  (L : InvertibleSheaf X)

local notation "S" => Spec (CommRingCat.of k)

/-- A tree of projective lines on which `L` has nonnegative component degrees summing to
`d`. Each gluing identifies a single rational point. The point can already lie on several
components, so no separate assumption on the singularities is needed. -/
inductive HasNonnegativeTreeDegree : X.IdealSheafData → ℕ → Prop
  /-- One component with degree computed by the intersection pairing. -/
  | line {I : X.IdealSheafData} {d : ℕ} (e : projectiveLine k ≅ I.subscheme)
      [e.hom.IsOver S]
      (h : intersectionNumber k (e.hom ≫ I.subschemeι) (LineBundleClass.mk L) = d) :
      HasNonnegativeTreeDegree I d
  /-- Joining two trees at a rational point adds the degrees. -/
  | union {I J : X.IdealSheafData} {d e : ℕ} [IsIso ((I ⊔ J).subscheme ↘ S)]
      (hI : HasNonnegativeTreeDegree I d) (hJ : HasNonnegativeTreeDegree J e) :
      HasNonnegativeTreeDegree (I ⊓ J) (d + e)

namespace HasNonnegativeTreeDegree

variable {k L} {I J P : X.IdealSheafData} {d e : ℕ}

local notation "H⁰(" I ")" => Cohomology (L.obj ⊗ pushforwardSubscheme I) 0

/-- Componentwise nonnegative degree on a rational tree implies global generation. -/
theorem isGloballyGenerated (h : HasNonnegativeTreeDegree k L I d) :
    ((InvertibleSheaf.pullback I.subschemeι).obj L).IsGloballyGenerated := by
  induction h with
  | @line I d f _ hd =>
    apply projectiveLine.isGloballyGenerated_of_iso f
    rw [← eulerDegree_mk, ← pullback_mk, ← pullback_mk, pullback_comp,
      ← intersectionNumber_def, hd]
    exact Int.natCast_nonneg _
  | union _ _ hI hJ =>
    exact isGloballyGenerated_pullback_inf_of_isIso (k := k) hI hJ

/-- First cohomology of the restricted line bundle vanishes, also after extension by zero
to the ambient scheme. -/
theorem subsingleton_cohomology_one (h : HasNonnegativeTreeDegree k L I d) :
    Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) 1) := by
  induction h with
  | @line I d f _ hd =>
    exact subsingleton_cohomology_one_tensor_pushforwardSubscheme_of_projectiveLine L f
      (by rw [hd]; omega)
  | @union I J _ _ _ hI _ hi hj =>
    have : PreservesLimits (tensorLeft L.obj) :=
      SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
    exact subsingleton_cohomology_one_tensor_pushforwardSubscheme_inf
      (LinearMap.surjective_coprod_of_surjective_left _
        (surjective_tensorRestrictionMap_of_isGloballyGenerated
          (k := k) (le_sup_left : I ≤ I ⊔ J) hI.isGloballyGenerated)) hi hj

/-- The number of independent sections on the tree is one plus the total degree. Each
joining point removes exactly one degree of freedom. -/
theorem finrank_cohomology_zero (h : HasNonnegativeTreeDegree k L I d) :
    Module.finrank k H⁰(I) = d + 1 := by
  induction h with
  | @line I d f _ hd =>
    rw [(I.cohomologyTensorPushforwardSubschemeEquivTwistingSheaf f L 0).finrank_eq, hd,
      projectiveLine.finrank_cohomology_zero_twistingSheaf]
    omega
  | @union I J d e _ hI _ hi hj =>
    have := Module.finite_of_finrank_eq_succ hi
    have := Module.finite_of_finrank_eq_succ hj
    have : PreservesLimits (tensorLeft L.obj) :=
      SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
    have hr := finrank_cohomology_zero_tensor_pushforwardSubscheme_inf_add
      (LinearMap.surjective_coprod_of_surjective_left _
        (surjective_tensorRestrictionMap_of_isGloballyGenerated
          (k := k) (le_sup_left : I ≤ I ⊔ J) hI.isGloballyGenerated))
    rw [finrank_cohomology_zero_tensor_pushforwardSubscheme_of_isIso k L (I ⊔ J), hi, hj] at hr
    omega

/-- The subspace of sections vanishing at a rational point has dimension exactly the
total degree, including when the point is shared by several components. -/
theorem finrank_ker_tensorRestrictionMap (h : HasNonnegativeTreeDegree k L I d)
    (hp : I ≤ P) [IsIso (P.subscheme ↘ S)] :
    Module.finrank k (LinearMap.ker (tensorRestrictionMap k L.obj hp)) = d := by
  have := Module.finite_of_finrank_eq_succ h.finrank_cohomology_zero
  have hs := surjective_tensorRestrictionMap_of_isGloballyGenerated
    (k := k) hp h.isGloballyGenerated
  rw [LinearMap.finrank_ker_eq_sub_of_surjective _ hs, h.finrank_cohomology_zero,
    finrank_cohomology_zero_tensor_pushforwardSubscheme_of_isIso, Nat.add_sub_cancel]

/-- On a degree-zero tree the value at any rational point determines a unique section. -/
theorem bijective_tensorRestrictionMap_of_zero (h : HasNonnegativeTreeDegree k L I 0)
    (hp : I ≤ P) [IsIso (P.subscheme ↘ S)] :
    Function.Bijective (tensorRestrictionMap k L.obj hp) := by
  have hd := h.finrank_cohomology_zero
  have hr := finrank_cohomology_zero_tensor_pushforwardSubscheme_of_isIso k L P
  have := Module.finite_of_finrank_eq_succ hd
  have := Module.finite_of_finrank_eq_succ (n := 0) hr
  have hs := surjective_tensorRestrictionMap_of_isGloballyGenerated
    (k := k) hp h.isGloballyGenerated
  exact OrzechProperty.bijective_of_surjective_of_finrank_le _ hs (hd.trans hr.symm).le

/-- Attaching a tree at one point gives unique extension of arbitrary sections exactly
when the attached tree has total degree zero. No condition on the original subscheme or
its degree is needed. -/
theorem bijective_restriction_iff (hJ : HasNonnegativeTreeDegree k L J e)
    (I : X.IdealSheafData) [IsIso ((I ⊔ J).subscheme ↘ S)] :
    Function.Bijective (tensorRestrictionMap k L.obj (inf_le_left : I ⊓ J ≤ I)) ↔ e = 0 := by
  have : PreservesLimits (tensorLeft L.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
  refine ⟨fun hb ↦ ?_, fun he ↦ bijective_tensorRestrictionMap_inf_le_left
    ((he ▸ hJ : HasNonnegativeTreeDegree k L J 0).bijective_tensorRestrictionMap_of_zero
      le_sup_right)⟩
  let f := tensorRestrictionMap k L.obj (le_sup_right : J ≤ I ⊔ J)
  have hk : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun y hy ↦ ?_
    have he : tensorRestrictionMap k L.obj le_sup_left (0 : H⁰(I)) = f y := by rw [map_zero, hy]
    obtain ⟨z, hz, rfl⟩ := exists_tensorRestrictionMap_eq _ y he
    rw [hb.1 (hz.trans (map_zero _).symm), map_zero]
  have hr := hJ.finrank_ker_tensorRestrictionMap (le_sup_right : J ≤ I ⊔ J)
  rw [← hr, hk, finrank_bot]

end HasNonnegativeTreeDegree

end AlgebraicGeometry.Scheme.IdealSheafData
