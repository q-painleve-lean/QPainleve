/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.DegreeZero
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.MulSequence
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import QPainleve.AlgebraicGeometry.Cohomology.LongExactSequence

/-! # Cohomology on a sum of divisors when one term has vanishing cohomology -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.Modules Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (F : X.Modules) [F.IsLocallyFree] [F.IsFiniteType] (I : X.IdealSheafData)
    {J : X.IdealSheafData}

/-- Restriction to `V(J)` induces a bijection if the kernel vanishes in the
current and following degrees. -/
theorem bijective_cohomologyMap_mulSequence_g (n : ℕ)
    (hi : Subsingleton (Cohomology
      (F ⊗ (J.sheaf ⊗ I.pushforwardSubscheme)) n))
    (hnext : Subsingleton (Cohomology
      (F ⊗ (J.sheaf ⊗ I.pushforwardSubscheme)) (n + 1))) :
    Function.Bijective (cohomologyMapBaseLinear k X
      ((mulSequence I J).map (tensorLeft F)).g n) := by
  rw [coe_cohomologyMapBaseLinear]
  exact bijective_cohomologyMap_of_subsingleton_kernel
    (shortExact_map_tensorLeft F (shortExact_mulSequence I J)) n hi hnext

/-- Inclusion of the kernel induces a bijection if the quotient vanishes in the
current degree and, for positive degrees, the preceding degree. -/
theorem bijective_cohomologyMap_mulSequence_f (n : ℕ)
    (hj : Subsingleton (Cohomology (F ⊗ J.pushforwardSubscheme) n))
    (hprev : n ≠ 0 → Subsingleton (Cohomology (F ⊗ J.pushforwardSubscheme) (n - 1))) :
    Function.Bijective (cohomologyMapBaseLinear k X
      ((mulSequence I J).map (tensorLeft F)).f n) := by
  rw [coe_cohomologyMapBaseLinear]
  exact bijective_cohomologyMap_of_subsingleton_quotient
    (shortExact_map_tensorLeft F (shortExact_mulSequence I J)) n hj hprev

namespace HasCohomologyInDegreeZero

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {I J : X.IdealSheafData} {F : X.Modules} [F.IsLocallyFree] [F.IsFiniteType] {d : ℕ}

/-- Compute the kernel term in the divisor sum sequence by twisting the line
bundle by the Cartier ideal before restricting to the other divisor. -/
theorem of_tensorProduct_ideal (hJ : J.IsEffectiveCartier)
    {L : InvertibleSheaf X}
    (hi : HasCohomologyInDegreeZero k
      ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) d) :
    HasCohomologyInDegreeZero k (L.obj ⊗ (J.sheaf ⊗ I.pushforwardSubscheme)) d :=
  hi.of_equiv fun n ↦ ⟨cohomologyBaseLinearEquivOfIso k
    ((α_ L.obj J.sheaf I.pushforwardSubscheme).symm ≪≫
      whiskerRightIso (whiskerLeftIso L.obj (eqToIso hJ.toInvertibleSheaf_obj.symm) ≪≫
        (L.tensorProductObjIso hJ.toInvertibleSheaf).symm) _) n⟩

/-- The quotient computes the sections if the kernel has no cohomology. -/
theorem mul_of_acyclic_kernel
    (hi : HasCohomologyInDegreeZero k
      (F ⊗ (J.sheaf ⊗ I.pushforwardSubscheme)) 0)
    (hj : HasCohomologyInDegreeZero k (F ⊗ J.pushforwardSubscheme) d) :
    HasCohomologyInDegreeZero k (F ⊗ (I * J).pushforwardSubscheme) d :=
  hj.of_equiv fun n ↦ ⟨LinearEquiv.ofBijective _
    (bijective_cohomologyMap_mulSequence_g k F I n (zero_iff.mp hi n)
      (zero_iff.mp hi (n + 1)))⟩

/-- The kernel computes the sections if the quotient has no cohomology. -/
theorem mul_of_acyclic_quotient
    (hi : HasCohomologyInDegreeZero k
      (F ⊗ (J.sheaf ⊗ I.pushforwardSubscheme)) d)
    (hj : HasCohomologyInDegreeZero k (F ⊗ J.pushforwardSubscheme) 0) :
    HasCohomologyInDegreeZero k (F ⊗ (I * J).pushforwardSubscheme) d :=
  hi.of_equiv fun n ↦ ⟨(LinearEquiv.ofBijective _
    (bijective_cohomologyMap_mulSequence_f k F I n (zero_iff.mp hj n)
      (fun _ ↦ zero_iff.mp hj (n - 1)))).symm⟩

end HasCohomologyInDegreeZero

end AlgebraicGeometry.Scheme.Modules
