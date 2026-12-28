/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Orbit.LocallyFinite

/-! # Locally finite vectors along an equivariant ray -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}

/-- Polynomial torsion for a monomial of nonzero degree belongs to
the intersection of the entire row. -/
theorem IsRayEquivariant.locallyFiniteSubmodule_le_iInf {u : N} {L : ℤ → Submodule K M}
    (hp : IsRayEquivariant a u L) (hl : Antitone L) (hex : ⨆ n, L n = ⊤)
    {x : Dual ℤ N} (hx : x u ≠ 0) :
    (a (of (ofAdd x))).locallyFiniteSubmodule ≤ ⨅ n, L n :=
  Module.End.locallyFiniteSubmodule_le_iInf_of_shift hl hex (hp.smul_mem_iff x) hx

end QPainleve.IntegralTorus
