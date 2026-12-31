/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import TauCeti.Algebra.Module.Submodule.Pointwise

/-! # Extending equivariant rows and translating opposite cuts -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R A M : Type*} [CommSemiring R] {q : Rˣ}
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M]
    [IsScalarTower R A M] {a : OrientedTorus o h q →ₐ[R] A}
    {v : ι → N} {P : ι → ℤ → Submodule R M}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

include he in
/-- Extending by the full module at missing rays still gives equivariant rows. -/
theorem isRayEquivariant_extend (u : N) : IsRayEquivariant a u (F u) := by
  classical
  by_cases hu : ∃ i, v i = u
  · rw [Function.extend_def, dite_eq_left hu]
    exact (congrArg (fun w ↦ IsRayEquivariant a w (P hu.choose)) hu.choose_spec).mp (he _)
  rw [Function.extend_apply' _ _ _ hu, isRayEquivariant_def]
  intro m n
  rw [Pi.top_apply, Pi.top_apply]
  have hm := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).map a
  exact top_unique (by simpa only [one_smul] using
    (Submodule.smul_top_le_smul_top_of_dvd (R := R) (M := M) (hm.dvd (a := 1))))

/-- Opposite cuts of two equivariant rows translate together under a monomial. -/
theorem smul_inf_opposite {u : N} {U V : ℤ → Submodule R M}
    (hu : IsRayEquivariant a u U) (hv : IsRayEquivariant a (-u) V)
    (m : Dual ℤ N) (r s : ℤ) :
    a (of (ofAdd m)) • (U r ⊓ V s) = U (r + m u) ⊓ V (s - m u) := by
  rw [sub_eq_add_neg, ← map_neg, ← (isRayEquivariant_def _ _ _).mp hu m r,
    ← (isRayEquivariant_def _ _ _).mp hv m s]
  have hu := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).map a
  rw [Submodule.pointwise_smul_def]
  exact Submodule.map_inf (DistribSMul.toLinearMap R M (a (of (ofAdd m)))) (hu.isSMulRegular M)

end QPainleve.IntegralTorus
