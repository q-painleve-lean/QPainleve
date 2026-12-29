/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.DegreeZero
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.MulSequence
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import QPainleve.AlgebraicGeometry.Cohomology.LongExactSequence

/-! # Cohomology on a sum of divisors when one term has vanishing cohomology -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.Modules Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : InvertibleSheaf X) (I : X.IdealSheafData) {J : X.IdealSheafData}
    (hJ : J.IsEffectiveCartier)

private noncomputable def mulSequenceLeftIso :
    L.obj ⊗ (mulSequence I J).X₁ ≅
      (L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme :=
  (α_ L.obj J.sheaf I.pushforwardSubscheme).symm ≪≫
    whiskerRightIso (whiskerLeftIso L.obj (eqToIso hJ.toInvertibleSheaf_obj.symm) ≪≫
      (L.tensorProductObjIso hJ.toInvertibleSheaf).symm) _

/-- Restriction to `V(J)` induces a bijection if the kernel vanishes in the
current and following degrees. -/
theorem bijective_cohomologyMap_mulSequence_g (n : ℕ)
    (hi : Subsingleton (Cohomology
      ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) n))
    (hnext : Subsingleton (Cohomology
      ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) (n + 1))) :
    Function.Bijective (cohomologyMapBaseLinear k X
      ((mulSequence I J).map (tensorLeft L.obj)).g n) := by
  rw [coe_cohomologyMapBaseLinear]
  exact bijective_cohomologyMap_of_subsingleton_kernel
    (shortExact_map_tensorLeft L.obj (shortExact_mulSequence I J)) n
    ((subsingleton_cohomology_congr (mulSequenceLeftIso L I hJ) n).mpr hi)
    ((subsingleton_cohomology_congr (mulSequenceLeftIso L I hJ) (n + 1)).mpr hnext)

/-- Inclusion of the kernel induces a bijection if the quotient vanishes in the
current degree and, for positive degrees, the preceding degree. -/
theorem bijective_cohomologyMap_mulSequence_f (n : ℕ)
    (hj : Subsingleton (Cohomology (L.obj ⊗ J.pushforwardSubscheme) n))
    (hprev : n ≠ 0 → Subsingleton (Cohomology (L.obj ⊗ J.pushforwardSubscheme) (n - 1))) :
    Function.Bijective (cohomologyMapBaseLinear k X
      ((mulSequence I J).map (tensorLeft L.obj)).f n) := by
  rw [coe_cohomologyMapBaseLinear]
  exact bijective_cohomologyMap_of_subsingleton_quotient
    (shortExact_map_tensorLeft L.obj (shortExact_mulSequence I J)) n hj hprev

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero

open TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {I J : X.IdealSheafData} (hJ : J.IsEffectiveCartier) {L : InvertibleSheaf X} {d : ℕ}

/-- The quotient computes the sections if the kernel has no cohomology. -/
theorem mul_of_acyclic_kernel
    (hi : HasCohomologyInDegreeZero k
      ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) 0)
    (hj : HasCohomologyInDegreeZero k (L.obj ⊗ J.pushforwardSubscheme) d) :
    HasCohomologyInDegreeZero k (L.obj ⊗ (I * J).pushforwardSubscheme) d :=
  hj.of_equiv fun n ↦ ⟨LinearEquiv.ofBijective _
    (L.bijective_cohomologyMap_mulSequence_g k I hJ n (zero_iff.mp hi n)
      (zero_iff.mp hi (n + 1)))⟩

/-- The kernel computes the sections if the quotient has no cohomology. -/
theorem mul_of_acyclic_quotient
    (hi : HasCohomologyInDegreeZero k
      ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) d)
    (hj : HasCohomologyInDegreeZero k (L.obj ⊗ J.pushforwardSubscheme) 0) :
    HasCohomologyInDegreeZero k (L.obj ⊗ (I * J).pushforwardSubscheme) d :=
  hi.of_equiv fun n ↦ ⟨(LinearEquiv.ofBijective _
    (L.bijective_cohomologyMap_mulSequence_f k I n (zero_iff.mp hj n)
      (fun _ ↦ zero_iff.mp hj (n - 1)))).symm.trans
        (cohomologyBaseLinearEquivOfIso k (L.mulSequenceLeftIso I hJ) n)⟩

end AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero
