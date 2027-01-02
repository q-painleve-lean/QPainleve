/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Flag
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport

/-! # Transport of ordered ray flags by intertwiners -/

public section

open Module TauCeti Multiplicative TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R W V : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V] {r : ℕ}
    {α : OrientedTorus o h q →ₐ[R] Module.End R W} {w : N}
    {β : OrientedTorus o h q →ₐ[R] Module.End R V}
    {P : ℤ → Submodule R W} {t : Fin r → R} {d : Fin r → ℕ}
    {C : ℤ → Fin (r + 1) → Submodule R W}

/-- Pull an ordered ray flag back through an equivariant linear equivalence. -/
theorem IsRayScalarFlag.comap (H : IsRayScalarFlag α w P t d C)
    (e : V ≃ₗ[R] W) (he : ∀ z, Function.Semiconj e (β z) (α z)) :
    IsRayScalarFlag β w (fun k ↦ (P k).comap e.toLinearMap) t d
      (fun k j ↦ (C k j).comap e.toLinearMap) := by
  have hi (z) : Function.Semiconj e.symm (α z) (β z) :=
    (he z).inverse_left e.symm_apply_apply e.apply_symm_apply
  simp only [Submodule.comap_equiv_eq_map_symm]
  refine ⟨fun j ↦ (H.equivariant j).map (e := e.symm.toLinearMap) hi, fun k ↦ ?_⟩
  simpa only [one_mul] using (H.flag k).map e.symm
    (T' := β (of (ofAdd (o.intersectionForm w)))) (u := 1)
    (fun x ↦ by rw [one_smul, hi])

end QPainleve.IntegralTorus
