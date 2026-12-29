/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# Effective Cartier divisors of degree one
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

/-- A zero degree effective Cartier divisor on a projective curve is empty. -/
theorem eulerDegree_inv_mk_toInvertibleSheaf_eq_zero_iff_eq_top
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hX : topologicalKrullDim X ≤ 1) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 0 ↔
      I = ⊤ := by
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hX
  have := hI.isFinite_subschemeι_comp (f := X ↘ Spec (.of k))
  rw [hI.eulerDegree_inv_mk_toInvertibleSheaf k I default, Nat.cast_eq_zero,
    Scheme.Hom.finrank_eq_zero_iff_notMem_range, ← I.isEmpty_subscheme_iff_eq_top]
  exact ⟨fun h ↦ ⟨fun p ↦ h ⟨p, Subsingleton.elim _ _⟩⟩, fun h ⟨p, _⟩ ↦ isEmptyElim p⟩

/-- An effective Cartier divisor on a projective curve has degree one exactly when
its closed subscheme maps isomorphically to the spectrum of the ground field. -/
theorem eulerDegree_inv_mk_toInvertibleSheaf_eq_one_iff_isIso
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hX : topologicalKrullDim X ≤ 1) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 1 ↔
      IsIso (I.subscheme ↘ Spec (.of k)) := by
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hX
  have := hI.isFinite_subschemeι_comp (f := X ↘ Spec (.of k))
  rw [I.over_eq_subschemeι_comp, hI.eulerDegree_inv_mk_toInvertibleSheaf k I default,
    Scheme.Hom.isIso_iff_finrank_eq_one _ default, Nat.cast_eq_one]

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
