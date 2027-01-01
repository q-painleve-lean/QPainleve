/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.RingTheory.PowerSeries.Basic
import QPainleve.RingTheory.PowerSeries.ElementaryModification

/-!
# Elementary modifications of lattices on the formal disc

An intermediate coefficient submodule between a projective lattice and its
multiple by the coordinate is already closed under all power series. If the
removed quotient is projective over the coefficients, the intermediate
submodule defines a projective lattice in the same punctured module.
-/

public section

open scoped PowerSeries
open Submodule

variable {R K M : Type*} [CommRing R] [CommRing K] [Algebra R⟦X⟧ K]
    [AddCommGroup M] [Module R M] [Module R⟦X⟧ M] [Module K M]
    [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ K M]

namespace TauCeti.ProjectiveLattice

/-- A projective quotient of the special fiber cuts out a unique projective
lattice with the prescribed underlying coefficient submodule. -/
theorem existsUnique_of_X_smul_le (L : ProjectiveLattice R⟦X⟧ K M)
    (hK : IsUnit (algebraMap R⟦X⟧ K PowerSeries.X)) {W : Submodule R M}
    (h : W ≤ L.toSubmodule.restrictScalars R)
    (hx : ∀ x ∈ L, (PowerSeries.X : R⟦X⟧) • x ∈ W)
    [Module.Projective R ((L.toSubmodule.restrictScalars R).Subquotient W)] :
    ∃! N : ProjectiveLattice R⟦X⟧ K M, N.toSubmodule.restrictScalars R = W := by
  let P : Submodule R⟦X⟧ M :=
    { W.toAddSubmonoid with
      smul_mem' := by
        intro f x hw
        change f • x ∈ W
        rw [f.eq_X_mul_shift_add_const, add_smul, mul_smul, ← PowerSeries.algebraMap_eq,
          IsScalarTower.algebraMap_smul]
        exact W.add_mem (hx _ (L.toSubmodule.smul_mem _ (h hw))) (W.smul_mem _ hw) }
  let e : (L.toSubmodule.restrictScalars R).Subquotient W ≃ₗ[R] L.toSubmodule.Subquotient P :=
    Quotient.restrictScalarsEquiv R (P.comap L.toSubmodule.subtype)
  have : Module.Projective R (L.toSubmodule.Subquotient P) := Module.Projective.of_equiv e
  obtain ⟨hf, hp, _⟩ := PowerSeries.finite_projective_of_le (N := P)
    (L := L.toSubmodule) h (k := 1) (by
      rw [pow_one]
      exact map_le_iff_le_comap.mpr fun _ hy ↦ hx _ hy)
  have hs : span K (P : Set M) = ⊤ := by
    refine top_unique ?_
    rw [← L.span_eq_top]
    apply span_le.mpr
    intro x hL
    rw [SetLike.mem_coe, ← (span K _).smul_mem_iff_of_isUnit hK,
      IsScalarTower.algebraMap_smul]
    exact subset_span (hx x hL)
  refine ⟨⟨P, Module.Finite.iff_fg.mp hf, hp, hs⟩, rfl, fun N hN ↦ ext fun x ↦ ?_⟩
  change x ∈ N.toSubmodule.restrictScalars R ↔ x ∈ W
  rw [hN]

end TauCeti.ProjectiveLattice
