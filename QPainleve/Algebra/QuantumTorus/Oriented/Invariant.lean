/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Basic
import TauCeti.Algebra.Module.Submodule.Pointwise

/-! # Characters acting on invariant submodules -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {S : Submodule R M}

/-- A character maps an invariant submodule onto itself because its inverse
also acts through the torus. -/
theorem map_character_eq_of_forall_mem_invtSubmodule
    (hs : ∀ l, S ∈ (a l).invtSubmodule) (m : Dual ℤ N) :
    S.map (a (of (ofAdd m))) = S := by
  let c := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).unit
  change Units.map a.toMonoidHom c • S = S
  rw [← MulAction.mem_stabilizer_iff]
  apply (Submodule.mem_stabilizer_iff_smul_le (g := Units.map a.toMonoidHom c) (N := S)).mpr
  exact ⟨(End.mem_invtSubmodule_iff_map_le _).mp (hs c),
    (End.mem_invtSubmodule_iff_map_le _).mp (hs ↑c⁻¹)⟩

end QPainleve.IntegralTorus
