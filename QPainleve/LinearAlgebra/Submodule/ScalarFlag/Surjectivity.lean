/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Orzech
import QPainleve.LinearAlgebra.End.Scalar
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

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
  rw [LinearMap.range_smul_id, Ideal.smul_top_eq_top_iff_sup_annihilator_eq_top] at hr
  rw [← Ideal.span_singleton_eq_top]
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
  let p : PrimeSpectrum R := ⟨m, hm.isPrime⟩
  have hs : p ∈ Module.support R V := by
    rw [← Module.rankAtStalk_pos_iff_mem_support, H.rank i p]
    exact Nat.pos_of_ne_zero hi
  exact hm.ne_top (top_unique (hr ▸ sup_le hle (Module.mem_support_iff_of_finite.mp hs)))

end Submodule
