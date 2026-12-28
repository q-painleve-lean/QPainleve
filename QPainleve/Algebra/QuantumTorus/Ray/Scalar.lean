/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant

/-! # Transport of the boundary scalar between arbitrary intermediate steps -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommGroup M] [Module R M]
    {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : N} {m : Dual ℤ N} (hm : m v = 1)

local notation "β" => o.intersectionForm v

local notation "B" => a (of (ofAdd β))

namespace IsRayEquivariant

variable {P Q : ℤ → Submodule R M} (hp : IsRayEquivariant a v P)
    (hq : IsRayEquivariant a v Q)

include hp hq

/-- Transport the lowering relation by any character, recording the exact
scalar on the target. Neither order nor finiteness of the two steps is needed. -/
theorem scalar_shift {i : ℤ} {t : R} (ht : ∀ x ∈ P i, B x - t • x ∈ Q i)
    (n : Dual ℤ N) : ∀ y ∈ P (i + n v),
      B y - (((q ^ n v : Rˣ) : R) * t) • y ∈ Q (i + n v) := by
  rw [isRayEquivariant_def] at hp hq
  rw [← hp n i, ← hq n i]
  let U := a (of (ofAdd n))
  have hc : B * U = ((q ^ n v : Rˣ) : R) • (U * B) := by
    rw [show U = a (of (ofAdd n)) from rfl, ← map_mul, ← map_mul,
      oriented_boundary_mul, map_smul]
  change ∀ y ∈ (P i).map U, _ ∈ (Q i).map U
  rintro _ ⟨x, hx, rfl⟩
  have he : B (U x) = ((q ^ n v : Rˣ) : R) • U (B x) := LinearMap.congr_fun hc x
  rw [he, mul_smul, ← smul_sub, ← map_smul U, ← map_sub]
  exact ((Q i).map U).smul_mem _ (Submodule.mem_map_of_mem (ht x hx))

include hm in
/-- It suffices to impose the scalar relation at degree zero. -/
theorem scalar_iff (t : R) (i : ℤ) :
    (∀ x ∈ P i, B x - (((q ^ i : Rˣ) : R) * t) • x ∈ Q i) ↔
      ∀ x ∈ P 0, B x - t • x ∈ Q 0 := by
  constructor
  · intro ht
    simpa [hm, ← mul_assoc, ← Units.val_mul] using hp.scalar_shift hq ht ((-i) • m)
  · intro ht
    simpa [hm] using hp.scalar_shift hq ht (i • m)

end IsRayEquivariant

end QPainleve.IntegralTorus
