/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Basic
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport

/-! # Isomorphisms of cyclic flags -/

public section

open scoped Pointwise
open MonomialFiber LinearEquiv Submodule

namespace QPainleve.ToricQConnection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

namespace HasCyclicFlag

variable {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    (h : HasCyclicFlag p z F m a u v t d L C)

variable {N : Type*} [AddCommGroup N] [Module R N] {z' F' : N ≃ₗ[R] N} (e : M ≃ₗ[R] N)
    (ez : ∀ x, e (z x) = z' (e x)) (eF : ∀ x, e (F x) = F' (e x))

include ez eF

include h in
/-- Simultaneous intertwiners transport the full cyclic flag, including
the commutation relation on the punctured space. -/
theorem map :
    HasCyclicFlag p z' F' m a u v t d (L.map e.toLinearMap)
      (fun j ↦ (C j).map e.toLinearMap) := by
  have E (i j : ℤ) (x : M) : e ((z ^ i * F ^ j) x) = (z' ^ i * F' ^ j) (e x) :=
    MulAction.apply_ordered_smul (f := e) (z := z) (F := F) (z' := z') (F' := F') ez eF i j x
  refine ⟨?_, h.cyclic.map (f := e.toLinearMap) ez eF, ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change F' (z' (e x)) = (p : R) • z' (F' (e x))
    rw [← ez, ← eF, ← eF, ← ez, ← e.map_smul]
    exact congrArg e (DFunLike.congr_fun h.relation x)
  · have H := h.flag.map e (T' := (z' ^ (-a) * F' ^ (m : ℤ)).toLinearMap)
      (u := 1) (fun x ↦ by rw [one_smul]; exact (E _ _ x).symm)
    rw [← h.cyclic.map_parameter_eq (f := e.toLinearMap) (smulOfUnit_commute p z)
      (smulOfUnit_commute p F) h.relation (smulOfUnit_smul p _) ez eF h.cyclic.bezout]
    simpa only [one_mul] using H

/-- The property of refining a cyclic lattice is invariant under
simultaneous conjugation of the two operators. -/
theorem map_iff :
    HasCyclicFlag p z' F' m a u v t d (L.map e.toLinearMap)
      (fun j ↦ (C j).map e.toLinearMap) ↔ HasCyclicFlag p z F m a u v t d L C := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.map e ez eF⟩
  have iz (y : N) : e.symm (z' y) = z (e.symm y) := by
    rw [LinearEquiv.symm_apply_eq, ez, e.apply_symm_apply]
  have iF (y : N) : e.symm (F' y) = F (e.symm y) := by
    rw [LinearEquiv.symm_apply_eq, eF, e.apply_symm_apply]
  simpa only [← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id] using
    H.map e.symm iz iF

end HasCyclicFlag

end QPainleve.ToricQConnection
