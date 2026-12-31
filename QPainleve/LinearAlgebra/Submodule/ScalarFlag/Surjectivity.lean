/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Orzech
import QPainleve.RingTheory.Flat.FaithfullyFlat.Finite
import QPainleve.RingTheory.Flat.FaithfullyFlat.Noncommutative

/-! # Surjectivity down a flag with finite successive quotients -/

public section

namespace Submodule

/-- Surjectivity at the top of a scalar flag implies surjectivity at every stage. -/
theorem IsScalarFlag.map_eq_self_of_map_last {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ}
    {Q P : Submodule R M} {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) (hP : P.map T = P)
    (j : Fin (n + 1)) : (F j).map T = F j := by
  induction j using Fin.reverseInduction with
  | last => rwa [H.last]
  | cast i ih =>
    have := H.finite i
    exact map_eq_self_of_finite_subquotient (H.monotone (Fin.castSucc_le_succ i))
      (H.invariant_of_last (map_le_iff_le_comap.mp hP.le) _) ih

/-- A positive-rank quotient forces its scalar to be a unit if the top maps onto itself. -/
theorem IsScalarFlag.isUnit_of_rank_ne_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ}
    {Q P : Submodule R M} {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) (hP : P.map T = P)
    {i : Fin n} (hi : d i ≠ 0) : IsUnit (c i) := by
  let V := (F i.succ).Subquotient (F i.castSucc)
  have : Module.Finite R V := H.finite i
  have : Module.Projective R V := H.projective i
  have hQ : Q ≤ Q.comap T := by
    simpa only [H.first] using H.invariant_of_last (map_le_iff_le_comap.mp hP.le) 0
  have hr : LinearMap.range (c i • (LinearMap.id : V →ₗ[R] V)) = ⊤ := by
    rw [← H.map_eq_smul_id hQ i, LinearMap.range_eq_top, Subquotient.map_surjective_iff,
      H.map_eq_self_of_map_last hP]
    exact le_sup_left
  have : FaithfulSMul R V := H.faithfulSMul_subquotient hi
  have : Module.FaithfullyFlat R V := Module.FaithfullyFlat.of_finite_of_faithfulSMul
  exact (Module.FaithfullyFlat.surjective_smul_iff_isUnit R V).mp (LinearMap.range_eq_top.mp hr)

end Submodule
