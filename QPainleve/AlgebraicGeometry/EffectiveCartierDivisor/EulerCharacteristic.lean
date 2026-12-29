/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-! # Restriction to a Cartier divisor of dimension at most one -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

universe u

/-- On a proper scheme, degree-two vanishing on the divisor suffices to
compute its Euler characteristic from the twisted ideal sequence. -/
theorem eulerCharBelow_sub_eulerCharBelow_mul_mk_of_dim_lt_two
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hd : topologicalKrullDim I.subscheme < 2) (a : LineBundleClass X) :
    eulerCharBelow k a 3 - eulerCharBelow k (a * LineBundleClass.mk hI.toInvertibleSheaf) 3 =
      eulerCharBelow k (pullback I.subschemeι a) 2 := by
  have : IsNoetherian I.subscheme := isNoetherian_of_finiteType (I.subscheme ↘ Spec (.of k))
  have : I.subscheme.IsSeparated := .of_isSeparated (I.subscheme ↘ Spec (.of k))
  have hd' : topologicalKrullDim I.subscheme ≤ 1 := by
    simpa using (ENat.WithBot.lt_add_one_iff (n := topologicalKrullDim I.subscheme) (m := 1)).mp
      (by norm_num; exact hd)
  obtain ⟨L, rfl⟩ := mk_surjective a
  exact hI.eulerCharBelow_sub_eulerCharBelow_mul_mk_of_subsingleton_cohomology_restriction k
    (subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one
      _ hd' 2 le_rfl)

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
