/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.QuantumTorus.WeightAction.BaseChange

/-! # Change of scalars for ray translates -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M]
    (a : OrientedTorus o h q →ₐ[R] Module.End R M)
    (S : Type*) [CommSemiring S] [Algebra R S]
    {v : N} {m : Dual ℤ N} (hm : m v = 1)

local notation "β" => o.intersectionForm v

/-- Extending each step as an image preserves the translation rule,
without flatness of the coefficient change. -/
theorem IsRayEquivariant.baseChange {P : ℤ → Submodule R M} (hp : IsRayEquivariant a v P) :
    IsRayEquivariant (baseChangeAction a S) v (fun i ↦ (P i).baseChange S) := by
  rw [isRayEquivariant_def] at hp ⊢
  intro n i
  rw [baseChangeAction_of, ← hp n i]
  exact (Submodule.baseChange_map (A := S) (a (of (ofAdd n))) (P i)).symm

/-- Constructing the family before or after changing the base gives identical images. -/
theorem rayOrderIso_baseChange (L : {L : Submodule R M // a (of (ofAdd β)) • L = L}) (i : ℤ) :
    ((rayOrderIso a hm L).val i).baseChange S =
      (rayOrderIso (baseChangeAction a S) hm ⟨L.val.baseChange S, by
        rw [baseChangeAction_of]
        exact ((Submodule.baseChange_map (A := S) (a (of (ofAdd β))) L.val).symm.trans
          (congrArg (Submodule.baseChange S) L.property))⟩).val i := by
  have H := (rayOrderIso a hm L).property.baseChange a S
  simpa using H.eq_zpow_smul (baseChangeAction a S) hm i

end QPainleve.IntegralTorus
