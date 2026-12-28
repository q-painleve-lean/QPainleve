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
  obtain ⟨b, hb⟩ := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).map a
  rw [← hb]
  exact top_unique ((Submodule.le_pointwise_smul_iff (g := b)).mpr le_top)

/-- Opposite cuts translate together under a monomial, even if a ray is absent. -/
theorem smul_inf_opposite (u : N) (m : Dual ℤ N) (r s : ℤ) :
    a (of (ofAdd m)) • (F u r ⊓ F (-u) s) =
      F u (r + m u) ⊓ F (-u) (s - m u) := by
  rw [sub_eq_add_neg, ← map_neg, ← (isRayEquivariant_def _ _ _).mp
    (isRayEquivariant_extend he u) m r, ← (isRayEquivariant_def _ _ _).mp
    (isRayEquivariant_extend he (-u)) m s]
  apply SetLike.coe_injective
  simp only [Submodule.coe_pointwise_smul, Submodule.coe_inf]
  have hu := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).map a
  exact (hu.isSMulRegular M).smul_set_inter

end QPainleve.IntegralTorus
