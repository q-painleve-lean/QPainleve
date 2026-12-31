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

include he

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

/-- Opposite cuts translate together under a monomial, even if a ray is absent. -/
theorem smul_inf_opposite (u : N) (m : Dual ℤ N) (r s : ℤ) :
    a (of (ofAdd m)) • (F u r ⊓ F (-u) s) =
      F u (r + m u) ⊓ F (-u) (s - m u) := by
  rw [sub_eq_add_neg, ← map_neg, ← (isRayEquivariant_def _ _ _).mp
    (isRayEquivariant_extend he u) m r, ← (isRayEquivariant_def _ _ _).mp
    (isRayEquivariant_extend he (-u)) m s]
  have hu := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).map a
  rw [Submodule.pointwise_smul_def]
  exact Submodule.map_inf (DistribSMul.toLinearMap R M (a (of (ofAdd m)))) (hu.isSMulRegular M)

end QPainleve.IntegralTorus

open QPainleve.IntegralTorus

namespace Orientation

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {v : N} {m : Dual ℤ N} (hm : m v = 1)
    {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {q : Rˣ}
    {a : OrientedTorus o h q →ₐ[R] A} {P Q : ℤ → Submodule R M}

/-- The coordinate preserves every mixed intersection on the transverse rows.
The rows need not be exhaustive or decreasing. -/
theorem X_smul_inf_transverse (hP : IsRayEquivariant a (o.transverse h m) P)
    (hQ : IsRayEquivariant a (-(o.transverse h m)) Q) (i j : ℤ) :
    (rayOperatorEquiv o h q hm a).X • (P i ⊓ Q j) = P i ⊓ Q j := by
  let X := (rayOperatorEquiv o h q hm a).X
  have he : X • (P i ⊓ Q j) = X • P i ⊓ X • Q j :=
    Submodule.map_inf (DistribSMul.toLinearMap R M X) (MulAction.injective X)
  exact he.trans (congrArg₂ (· ⊓ ·)
    (by simpa [X] using hP.X_smul a hm i)
    (by simpa [X] using hQ.X_smul a hm j))

end Orientation
