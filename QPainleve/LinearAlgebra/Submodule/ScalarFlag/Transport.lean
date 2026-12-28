/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic

/-! # Transport and invariance of scalar flags -/

public section

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)

include H

/-- An intertwiner up to a scalar transports a flag, rescaling all
the prescribed eigenvalues by the same factor. -/
theorem map {N : Type*} [AddCommGroup N] [Module R N] {T' : Module.End R N}
    (e : M ≃ₗ[R] N) {u : R} (he : ∀ x, T' (e x) = u • e (T x)) :
    IsScalarFlag T' (fun i ↦ u * c i) d (Q.map e.toLinearMap) (P.map e.toLinearMap)
      (fun j ↦ (F j).map e.toLinearMap) := by
  refine H.of_gradeEquiv (congrArg _ H.first) (congrArg _ H.last)
    (fun _ _ h ↦ map_mono (H.monotone h)) (fun _ ↦ Subquotient.congr e rfl rfl) ?_
  rintro i _ ⟨x, hx, rfl⟩
  rw [LinearEquiv.coe_toLinearMap, he, mul_smul, ← smul_sub, ← _root_.map_smul e (c i), ← map_sub]
  exact smul_mem _ _ (mem_map_of_mem (H.scalar i x hx))

/-- If the scalars are units and the operator maps the bottom onto itself,
it maps every intermediate stage onto itself. No inverse on the ambient
module is needed. -/
theorem map_eq_self (hQ : Q.map T = Q) (hc : ∀ i, IsUnit (c i)) (j : Fin (n + 1)) :
    (F j).map T = F j := by
  refine le_antisymm (map_le_iff_le_comap.mpr
    (H.invariant (map_le_iff_le_comap.mp hQ.le) j)) ?_
  induction j using Fin.induction with
  | zero => rw [H.first, hQ]
  | succ i ih =>
    intro x hx
    apply (smul_mem_iff_of_isUnit _ (hc i)).mp
    have hl := H.monotone (Fin.castSucc_le_succ i)
    exact (sub_mem_iff_right _ (mem_map_of_mem hx)).mp (map_mono hl (ih (H.scalar i x hx)))

end Submodule.IsScalarFlag
