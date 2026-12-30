/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

/-! # Sheaves with finite cohomology concentrated in degree zero -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

section

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- A sheaf whose global sections form a finite module of finrank `d`, with no higher cohomology. -/
structure HasCohomologyInDegreeZero (M : X.Modules) (d : ℕ) : Prop where
  /-- Global sections form a finitely generated module. -/
  finite : Module.Finite k (Cohomology M 0)
  /-- Finrank of global sections. -/
  finrank : Module.finrank k (Cohomology M 0) = d
  /-- All higher cohomology vanishes. -/
  vanishing (n : ℕ) : Subsingleton (Cohomology M (n + 1))

namespace HasCohomologyInDegreeZero

variable {k} {M N : X.Modules} {d : ℕ}

/-- Transport along degreewise cohomology isomorphisms. -/
theorem of_equiv (h : HasCohomologyInDegreeZero k N d)
    (e : ∀ q : ℕ, Nonempty (Cohomology M q ≃ₗ[k] Cohomology N q)) :
    HasCohomologyInDegreeZero k M d := by
  obtain ⟨e₀⟩ := e 0
  have := h.finite
  refine ⟨Module.Finite.equiv e₀.symm, e₀.finrank_eq.trans h.finrank, fun n ↦ ?_⟩
  exact (e (n + 1)).some.toEquiv.subsingleton_congr.mpr (h.vanishing n)

/-- Transport concentration and the rank of sections along a sheaf isomorphism. -/
theorem of_iso (h : HasCohomologyInDegreeZero k N d) (e : M ≅ N) :
    HasCohomologyInDegreeZero k M d :=
  h.of_equiv fun q ↦ ⟨cohomologyBaseLinearEquivOfIso k e q⟩

end HasCohomologyInDegreeZero

end

namespace HasCohomologyInDegreeZero

variable {X : Scheme.{u}} {k : Type u} [CommRing k] [IsDomain k] [X.Over (Spec (.of k))]
    {M : X.Modules} [Module.IsTorsionFree k (Cohomology M 0)]

/-- For torsion-free global sections, rank zero detects vanishing in all degrees. -/
theorem zero_iff :
    HasCohomologyInDegreeZero k M 0 ↔ ∀ n : ℕ, Subsingleton (Cohomology M n) := by
  constructor
  · intro h n
    have := h.finite
    cases n with
    | zero => exact Module.finrank_zero_iff.mp h.finrank
    | succ n => exact h.vanishing n
  · intro h
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton, fun _ ↦ inferInstance⟩

end HasCohomologyInDegreeZero

end AlgebraicGeometry.Scheme.Modules
