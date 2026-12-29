/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# Finite effective Cartier divisors of degree zero or one
-/

public section

open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A finite subscheme over a field has rank zero exactly when it is empty. -/
theorem finrank_subschemeι_comp_eq_zero_iff (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (I : X.IdealSheafData)
    [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))] (s : Spec (.of k)) :
    (I.subschemeι ≫ X ↘ Spec (.of k)).finrank s = 0 ↔ I = ⊤ := by
  rw [Scheme.Hom.finrank_eq_zero_iff_notMem_range, ← I.isEmpty_subscheme_iff_eq_top]
  exact ⟨fun h ↦ ⟨fun p ↦ h ⟨p, Subsingleton.elim _ _⟩⟩, fun h ⟨p, _⟩ ↦ isEmptyElim p⟩

namespace IsEffectiveCartier

/-- A finite effective Cartier divisor of degree zero is empty. -/
theorem eulerDegree_inv_mk_toInvertibleSheaf_eq_zero_iff_eq_top
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {I : X.IdealSheafData} [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hI : I.IsEffectiveCartier) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 0 ↔
      I = ⊤ := by
  rw [hI.eulerDegree_inv_mk_toInvertibleSheaf k I default, Nat.cast_eq_zero,
    finrank_subschemeι_comp_eq_zero_iff]

/-- A finite effective Cartier divisor has degree one exactly when
its closed subscheme maps isomorphically to the spectrum of the ground field. -/
theorem eulerDegree_inv_mk_toInvertibleSheaf_eq_one_iff_isIso
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {I : X.IdealSheafData} [IsFinite (I.subschemeι ≫ X ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hI : I.IsEffectiveCartier) :
    LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 1 ↔
      IsIso (I.subscheme ↘ Spec (.of k)) := by
  rw [I.over_eq_subschemeι_comp, hI.eulerDegree_inv_mk_toInvertibleSheaf k I default,
    Scheme.Hom.isIso_iff_finrank_eq_one _ default, Nat.cast_eq_one]

end IsEffectiveCartier

end AlgebraicGeometry.Scheme.IdealSheafData
