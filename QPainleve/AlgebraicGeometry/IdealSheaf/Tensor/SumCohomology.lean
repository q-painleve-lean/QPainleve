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
import TauCeti.AlgebraicGeometry.IdealSheaf.MulSequence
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

/-- Restriction to `V(J)` preserves cohomology when the twist by `J` on `V(I)` has
vanishing cohomology in every degree. -/
theorem nonempty_cohomology_mul_equiv_right
    (hI : ∀ q, Subsingleton (Cohomology
      ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) q)) (n : ℕ) :
    Nonempty (Cohomology (L.obj ⊗ (I * J).pushforwardSubscheme) n ≃ₗ[k]
      Cohomology (L.obj ⊗ J.pushforwardSubscheme) n) := by
  have hs := shortExact_map_tensorLeft L.obj (shortExact_mulSequence I J)
  have hv := fun q ↦ (subsingleton_cohomology_congr (mulSequenceLeftIso L I hJ) q).mpr (hI q)
  refine ⟨LinearEquiv.ofBijective
    (cohomologyMapBaseLinear k X ((mulSequence I J).map (tensorLeft L.obj)).g n) ?_⟩
  rw [coe_cohomologyMapBaseLinear]
  exact bijective_cohomologyMap_of_subsingleton_kernel hs n (hv n) (hv (n + 1))

/-- If the restriction to `V(J)` has vanishing cohomology, cohomology on `V(I * J)`
identifies with that of the twist by `J` on `V(I)`. -/
theorem nonempty_cohomology_mul_equiv_left
    (hv : ∀ q, Subsingleton (Cohomology (L.obj ⊗ J.pushforwardSubscheme) q)) (n : ℕ) :
    Nonempty (Cohomology (L.obj ⊗ (I * J).pushforwardSubscheme) n ≃ₗ[k]
      Cohomology ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) n) := by
  have hs := shortExact_map_tensorLeft L.obj (shortExact_mulSequence I J)
  refine ⟨(LinearEquiv.ofBijective
    (cohomologyMapBaseLinear k X ((mulSequence I J).map (tensorLeft L.obj)).f n) ?_).symm.trans
      (cohomologyBaseLinearEquivOfIso k (mulSequenceLeftIso L I hJ) n)⟩
  rw [coe_cohomologyMapBaseLinear]
  exact bijective_cohomologyMap_of_subsingleton_quotient hs n (hv n) (fun _ ↦ hv (n - 1))

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero

open TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {I J : X.IdealSheafData} (hJ : J.IsEffectiveCartier) {L : InvertibleSheaf X} {d : ℕ}

/-- The quotient computes the sections if the kernel has no cohomology. -/
theorem mul_of_left_zero
    (hi : HasCohomologyInDegreeZero k
      ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) 0)
    (hj : HasCohomologyInDegreeZero k (L.obj ⊗ J.pushforwardSubscheme) d) :
    HasCohomologyInDegreeZero k (L.obj ⊗ (I * J).pushforwardSubscheme) d :=
  hj.of_equiv (L.nonempty_cohomology_mul_equiv_right k I hJ (zero_iff.mp hi))

/-- The kernel computes the sections if the quotient has no cohomology. -/
theorem mul_of_right_zero
    (hi : HasCohomologyInDegreeZero k
      ((L.tensorProduct hJ.toInvertibleSheaf).obj ⊗ I.pushforwardSubscheme) d)
    (hj : HasCohomologyInDegreeZero k (L.obj ⊗ J.pushforwardSubscheme) 0) :
    HasCohomologyInDegreeZero k (L.obj ⊗ (I * J).pushforwardSubscheme) d :=
  hi.of_equiv (L.nonempty_cohomology_mul_equiv_left k I hJ (zero_iff.mp hj))

end AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero
