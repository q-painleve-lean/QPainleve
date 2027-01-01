/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Laurent

/-!
# Homogeneous operators in a Laurent representation

The homogeneous component of degree `n` acts semilinearly over the substitution
`T ↦ qⁿ T`. In degree one a complementary character gives an invertible shift.
-/

public noncomputable section

open Module Multiplicative LaurentPolynomial TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] (a : OrientedTorus o h q →ₐ[R] Module.End R M)
    {x y : Dual ℤ N}

local notation "X" => Orientation.projectionX o h q x
local notation "act" => Module.compHom M
  (AlgHom.toRingHom (laurentEval (R := R)
    (Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a)) X)))

/-- The commutation law with every Laurent scalar in any representation.
No primitivity of the projection or invertibility of the operator is needed. -/
theorem map_smul_of_mem_projectionGrade {n : ℤ} {u : OrientedTorus o h q}
    (hu : u ∈ o.projectionGrade h q x n) (p : R[T;T⁻¹]) (m : M) :
    letI := act
    a u (p • m) = rescale R (q ^ n) p • a u m := by
  let L := laurentEval (R := R) (Units.map a.toMonoidHom X)
  change a u (L p m) = L (rescale R (q ^ n) p) (a u m)
  have he : L = a.comp (laurentEval X) := (comp_laurentEval a X).symm
  rw [he, AlgHom.comp_apply, AlgHom.comp_apply, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    o.mul_laurentEval_of_mem_projectionGrade h q hu]

variable (hy : y (o.transverse h x) = 1)

/-- The shift attached to a complement, with coordinate `X = q Zₓ` and shift `Zᵧ`. -/
def projectionShift (hy : y (o.transverse h x) = 1) :
    letI := act
    M →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] M :=
  letI := act
  { toFun := a (of (ofAdd y))
    map_add' := map_add _
    map_smul' := fun p m ↦ by
      have he := map_smul_of_mem_projectionGrade a (o.of_mem_projectionGrade h q x y) p m
      rw [hy, zpow_one] at he
      change _ = rescaleEquiv q p • a (of (ofAdd y)) m
      rw [rescaleEquiv_apply]
      exact he }

@[simp] theorem projectionShift_apply (m : M) :
    letI := act
    projectionShift a hy m = a (of (ofAdd y)) m := by rfl

theorem bijective_projectionShift :
    letI := act
    Function.Bijective (projectionShift a hy) :=
  MulAction.bijective (Units.map a.toMonoidHom
    (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd y)).unit)

/-- Shearing the complement multiplies the output by a Laurent monomial,
without a power of `q`. -/
theorem projectionShift_add_smul (k : ℤ) (m : M) :
    letI := act
    projectionShift a (show (y + k • x) (o.transverse h x) = 1 by simp [hy]) m =
      (T k : R[T;T⁻¹]) • projectionShift a hy m := by
  let := act
  rw [projectionShift_apply, projectionShift_apply, o.of_add_smul_projection h q hy, map_mul]
  change _ = laurentEval (R := R) (Units.map a.toMonoidHom X) (T k) _
  erw [← comp_laurentEval a X, AlgHom.comp_apply, laurentEval_T, mul_apply_eq_comp]

end QPainleve.IntegralTorus
