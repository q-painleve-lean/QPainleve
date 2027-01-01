/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Inclusion
public import TauCeti.RingTheory.Grassmannian.Incidence

/-! # Equations for transport of Grassmannian points -/

public section

namespace Module.Grassmannian

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {k l : ℕ}
    (P : Grassmannian R M k) (f : M →ₗ[R] N) (Q : Grassmannian R N l)

/-- Transport is the inclusion of the image in the target step. -/
theorem mapIncidenceLocus_eq_inclusionIdeal :
    P.mapIncidenceLocus f Q = (P.toSubmodule.map f).inclusionIdeal Q.toSubmodule := by
  rw [mapIncidenceLocus_def, Submodule.inclusionIdeal_def, Submodule.map_comp]

/-- Incidence for the scalar extensions of the original points is defined by the
extended ideal. -/
@[simp] theorem mapIncidenceLocus_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    (P.baseChange S).mapIncidenceLocus (f.baseChange S) (Q.baseChange S) =
      Ideal.map (algebraMap R S) (P.mapIncidenceLocus f Q) := by
  rw [mapIncidenceLocus_eq_inclusionIdeal, mapIncidenceLocus_eq_inclusionIdeal,
    toSubmodule_baseChange, toSubmodule_baseChange, ← Submodule.baseChange_map,
    Submodule.inclusionIdeal_baseChange]

end Module.Grassmannian
