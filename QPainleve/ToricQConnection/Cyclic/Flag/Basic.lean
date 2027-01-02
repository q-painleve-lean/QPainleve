/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step.Basic
public import QPainleve.Algebra.Module.Submodule.Pointwise.Scalar
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic

/-! # Ordered scalar flags at one cyclic end

The operators act linearly over the coefficient ring. The lattice and
the flag are viewed as submodules of the punctured space over that ring.
The values supplied to the predicate are the boundary values, inverted
in the chart at infinity. The raw turn carries the additional power of p.
-/

public section

open scoped Pointwise
open LinearEquiv Submodule

namespace QPainleve.ToricQConnection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

/-- A cyclic step together with the inverse images of an ordered flag
on its first quotient. Equal values are allowed. -/
@[mk_iff] structure HasCyclicFlag (p : Rˣ) (z F : M ≃ₗ[R] M) (m : ℕ)
    (a u v : ℤ) (t : Fin r → R) (d : Fin r → ℕ)
    (L : Submodule R M) (C : Fin (r + 1) → Submodule R M) : Prop where
  relation : F * z = smulOfUnit p * z * F
  cyclic : HasCyclicStep z F m a u v L
  flag : IsScalarFlag (z ^ (-a) * F ^ (m : ℤ)).toLinearMap
    (fun i ↦ (↑(p ^ ((a - 1) * ((m : ℤ) - 1) / 2)) : R) * t i)
    d ((z ^ u * F ^ v) • L) L C

namespace HasCyclicFlag

variable {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    (h : HasCyclicFlag p z F m a u v t d L C)

include h

/-- Every Bézout parameter defines the same first quotient and the same flag. -/
theorem change {u' v' : ℤ} (hb : (m : ℤ) * u' + a * v' = 1) :
    HasCyclicFlag p z F m a u' v' t d L C := by
  have hz := smulOfUnit_commute p z
  have hf := smulOfUnit_commute p F
  have hp := smulOfUnit_smul p L
  refine ⟨h.relation, h.cyclic.change hz hf h.relation hp hb, ?_⟩
  rw [h.cyclic.parameter_eq hz hf h.relation hp hb]
  exact h.flag

end HasCyclicFlag

end QPainleve.ToricQConnection
