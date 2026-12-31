/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Basic
import QPainleve.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Module.Submodule.Pointwise

/-! # Characters acting on invariant submodules -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [CommSemiring K] {q : Kˣ}
    [AddCommMonoid M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {S : Submodule K M}

/-- Coefficient submodules stable under the full torus action, ordered by inclusion. -/
abbrev InvariantSubmodule (ρ : OrientedTorus o h q →ₐ[K] Module.End K M) :=
  {S : Submodule K M // ∀ l, S ∈ (ρ l).invtSubmodule}

section

variable {R L W : Type*} [Semiring R] [Semiring L] [SMul K R] [SMul R L]
    [Module R M] [IsScalarTower K R M] [AddCommMonoid W] [Module R W] [Module L W]
    [IsScalarTower R L W] (f : M →ₗ[R] W) (V : Submodule L W)
    (hD : ∀ l, ((V.restrictScalars R).comap f).restrictScalars K ∈ (a l).invtSubmodule)

/-- Bundle a full preimage given its invariance under the torus. -/
def InvariantSubmodule.comap : InvariantSubmodule a :=
  ⟨((V.restrictScalars R).comap f).restrictScalars K, hD⟩

@[simp] theorem InvariantSubmodule.coe_comap :
    (InvariantSubmodule.comap f V hD).val =
      ((V.restrictScalars R).comap f).restrictScalars K := (rfl)

end

/-- On coefficient submodules the opposite character undoes the original
character. The twisting scalar is a unit and preserves every submodule. -/
@[simp] theorem map_character_map_inv_character (a : OrientedTorus o h q →ₐ[K] Module.End K M)
    (m : Multiplicative (Dual ℤ N)) (S : Submodule K M) :
    (S.map (a (of m))).map (a (of m⁻¹)) = S := by
  change a (of m⁻¹) • a (of m) • S = S
  rw [← mul_smul, ← map_mul, TwistedMonoidAlgebra.of_mul_of, inv_mul_cancel,
    TwistedMonoidAlgebra.of_one, map_smul, map_one,
    Algebra.smul_def, mul_smul, one_smul]
  exact Submodule.units_map_algebraMap_smul (A := Module.End K M) _ S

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
