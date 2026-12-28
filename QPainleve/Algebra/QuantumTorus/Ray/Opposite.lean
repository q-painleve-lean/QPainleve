/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant

/-! # Membership in a translated step -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus.IsRayEquivariant

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R A M : Type*} [CommSemiring R] {q : Rˣ}
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M]
    [IsScalarTower R A M] {a : OrientedTorus o h q →ₐ[R] A} {v : N}
    {P : ℤ → Submodule R M} (hp : IsRayEquivariant a v P)

include hp

/-- A monomial reflects membership in the step it translates. -/
theorem smul_mem_iff (m : Dual ℤ N) (n : ℤ) (x : M) :
    a (of (ofAdd m)) • x ∈ P (n + m v) ↔ x ∈ P n := by
  rw [← (isRayEquivariant_def _ _ _).mp hp m n]
  rw [← SetLike.mem_coe, Submodule.coe_pointwise_smul, ← SetLike.mem_coe (p := P n)]
  have hu := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).map a
  exact Function.Injective.mem_set_image (hu.isSMulRegular M)

/-- Every monomial preserves the intersection of a row. -/
theorem smul_mem_iInf (m : Dual ℤ N) {x : M} (hx : x ∈ ⨅ n, P n) :
    a (of (ofAdd m)) • x ∈ ⨅ n, P n := by
  refine (Submodule.mem_iInf _).mpr fun n ↦ ?_
  simpa only [sub_add_cancel] using (hp.smul_mem_iff m (n - m v) x).mpr
    ((Submodule.mem_iInf _).mp hx _)

end QPainleve.IntegralTorus.IsRayEquivariant

namespace QPainleve.IntegralTorus

/-- For an endomorphism action, the image of a step is its translate. -/
theorem IsRayEquivariant.map_eq {N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {q : Rˣ}
    {a : OrientedTorus o h q →ₐ[R] Module.End R M} {u : N} {L : ℤ → Submodule R M}
    (hp : IsRayEquivariant a u L) (m : Dual ℤ N) (r : ℤ) :
    (L r).map (a (of (ofAdd m))) = L (r + m u) :=
  (isRayEquivariant_def _ _ _).mp hp m r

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
  apply SetLike.coe_injective
  rw [Submodule.coe_pointwise_smul, Submodule.top_coe]
  exact Set.smul_set_univ (a := b)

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
