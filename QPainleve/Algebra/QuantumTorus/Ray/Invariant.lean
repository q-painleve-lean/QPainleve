/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import QPainleve.Algebra.QuantumTorus.Oriented.Invariant
import QPainleve.Algebra.MonoidAlgebra.Twisted.Invariant

/-! # The constant ray filtration and invariant submodules -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {S : Submodule R M}

/-- An invariant submodule is equivalently a constant equivariant filtration
on any chosen ray. -/
theorem forall_mem_invtSubmodule_iff_isRayEquivariant_const (u : N) :
    (∀ l, S ∈ (a l).invtSubmodule) ↔ IsRayEquivariant a u (fun _ ↦ S) := by
  rw [isRayEquivariant_def]
  constructor
  · exact fun hs m _ ↦ map_character_eq_of_forall_mem_invtSubmodule hs m
  intro he
  exact forall_mem_invtSubmodule_iff_of.mpr fun m ↦
    (End.mem_invtSubmodule_iff_map_le _).mpr (he m.toAdd 0).le

variable {w : N} {x : Dual ℤ N} (hw : x w = 1)

include hw in
/-- With the degree-one character already acting onto S, torus invariance
reduces to the boundary character acting onto S. -/
theorem forall_mem_invtSubmodule_iff_map_eq
    (hx : S.map (a (of (ofAdd x))) = S) :
    (∀ l, S ∈ (a l).invtSubmodule) ↔ S.map (a (of (ofAdd (o.intersectionForm w)))) = S := by
  rw [forall_mem_invtSubmodule_iff_isRayEquivariant_const w, isRayEquivariant_iff a hw]
  have hx' : (rayOperatorEquiv o h q hw a).X • S = S := by
    change ((rayOperatorEquiv o h q hw a).X : Module.End R M) • S = _
    rw [rayOperatorEquiv_X, Algebra.smul_def, mul_smul,
      show a (of (ofAdd x)) • S = S from hx]
    exact Submodule.units_map_algebraMap_smul (A := Module.End R M) q S
  have hf : (rayOperatorEquiv o h q hw a).F • S =
      S.map (a (of (ofAdd (o.intersectionForm w)))) := by
    change ((rayOperatorEquiv o h q hw a).F : Module.End R M) • S = _
    rw [rayOperatorEquiv_F]
    rfl
  simp only [hx', hf, forall_const, true_and]

end QPainleve.IntegralTorus
