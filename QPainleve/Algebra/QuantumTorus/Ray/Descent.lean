/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import QPainleve.RingTheory.Flat.ModuleDescent.Canonical.Submodule
import QPainleve.RingTheory.Flat.ModuleDescent.Canonical.Hom
import QPainleve.RingTheory.Flat.ModuleDescent.Filtered

/-! # Descent of equivariant ray rows -/

public section

open scoped Pointwise TensorProduct
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2}

section

variable {R S W : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {q : Rˣ}
    [AddCommMonoid W] [Module R W] {α : OrientedTorus o h q →ₐ[R] Module.End R W} {w : N}
    {U : ℤ → Submodule S (S ⊗[R] W)}
    (H : IsRayEquivariant (baseChangeAction α S) w U)

include H

/-- Stability under the coaction propagates along the character orbit
of a cut, even when the ray is not primitive. -/
theorem IsRayEquivariant.stable_add {n : ℤ} (hn : (ModuleDescent.baseChange R S W).Stable (U n))
    (χ : Dual ℤ N) : (ModuleDescent.baseChange R S W).Stable (U (n + χ w)) := by
  rw [← (isRayEquivariant_def _ _ _).mp H χ n, baseChangeAction_of]
  exact (ModuleDescent.compatibleHom_baseChange S (α (of (ofAdd χ)))).stable_map hn

/-- On a primitive ray, checking one cut suffices for stability of the row. -/
theorem IsRayEquivariant.stable_of_apply (hw : IsPrimitive w) {n : ℤ}
    (hn : (ModuleDescent.baseChange R S W).Stable (U n)) (k : ℤ) :
    (ModuleDescent.baseChange R S W).Stable (U k) := by
  obtain ⟨χ, hχ⟩ := isPrimitive_def.mp hw
  simpa only [LinearMap.smul_apply, hχ, smul_eq_mul, mul_one, add_sub_cancel] using
    H.stable_add hn ((k - n) • χ)

end

end QPainleve.IntegralTorus
