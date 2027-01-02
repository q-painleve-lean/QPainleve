/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Span
public import TauCeti.RingTheory.LocalProperties.Fiber
import QPainleve.LinearAlgebra.Quotient.Subquotient.Flag
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# Surjectivity from a single ordered flag

Lifting along successive quotients gives representatives modulo the
first translate. Iterating through one period makes the error divisible
by the coordinate. Nakayama then lifts to the entire lattice. Only the
graded surjectivity test can be made on fibres. Preservation of the steps
is imposed over the coefficient ring itself.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti Submodule LinearEquiv

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {p q : Rˣ} {F : M ≃ₗ[R] M} {G : N ≃ₗ[R] N} {m r : ℕ} {a : ℤ}
    {t t' : Fin r → R} {d d' : Fin r → ℕ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} {K : ProjectiveLattice R⟦X⟧ R⸨X⸩ N}
    (D : CyclicEndFlag p F m a t d L) (E : CyclicEndFlag q G m a t' d' K)
    {f : M →ₗ[R⟦X⟧] N} (hF : ∀ x, f (F x) = G (f x))

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

include hF

variable (h : ∀ j : Fin (r + 1), (D.stage j).toSubmodule.restrictScalars R ≤
  ((E.stage j).toSubmodule.restrictScalars R).comap (f.restrictScalars R))

include h

private theorem map_top_eq_of_surjective
    (hs : ∀ i : Fin r, Function.Surjective
        (Subquotient.map (f.restrictScalars R) (h i.succ) (h i.castSucc))) :
    L.toSubmodule.map f = K.toSubmodule := by
  obtain ⟨u, v, hD⟩ := D.flag
  have hE := E.hasCyclicFlag hD.cyclic.bezout
  have hi := (hD.cyclic.map (f := f.restrictScalars R) (z' := coordinate R N) (F' := G)
    (fun x ↦ by simp) hF).step
  have hl := le_map_sup_of_surjective_subquotient h hD.flag.monotone hs (Fin.last r)
  rw [hD.flag.last, hE.flag.last, hE.flag.first] at hl
  have hn := le_sup_pow_smul_of_smul_le hi hl m
  rw [hE.cyclic.period (smulOfUnit_commute q _) (smulOfUnit_commute q _) hE.relation
    (smulOfUnit_smul q _), smul_restrictScalars_of_forall (coordinate R N)
      (PowerSeries.X : R⟦X⟧) coordinate_apply_eq_X_smul, ← restrictScalars_map,
    ← restrictScalars_sup, restrictScalars_le, ← ideal_span_singleton_smul] at hn
  have hm := map_le_iff_le_comap.mpr (h (Fin.last r))
  rw [hD.flag.last, hE.flag.last, ← restrictScalars_map, restrictScalars_le] at hm
  exact le_antisymm hm (le_of_le_smul_of_le_jacobson (Module.Finite.iff_fg.mp inferInstance)
    (by rw [Ideal.span_singleton_le_iff_mem, PowerSeries.mem_jacobson_iff]; simp) hn)

/-- For an intertwiner preserving the ordered steps, surjectivity on
all translated lattices is equivalent to surjectivity on the successive
quotients at degree zero. The two multiplicity lists may differ. -/
theorem forall_map_lattice_eq_iff_surjective_subquotient :
    (∀ k j, (D.lattice k j).toSubmodule.map f = (E.lattice k j).toSubmodule) ↔
      ∀ i : Fin r, Function.Surjective
        (Subquotient.map (f.restrictScalars R) (h i.succ) (h i.castSucc)) := by
  obtain ⟨u, v, hD⟩ := D.flag
  constructor
  · intro he i
    rw [Subquotient.map_surjective_iff, ← restrictScalars_map,
      (D.map_lattice_eq_iff E hF 0 i.succ i.succ).mp (he 0 i.succ)]
    exact le_sup_left
  intro hs k j
  have ht := D.map_top_eq_of_surjective E hF h hs
  have h₀ : (E.stage 0).toSubmodule.restrictScalars R ≤
      ((D.stage 0).toSubmodule.restrictScalars R).map (f.restrictScalars R) := by
    rw [← restrictScalars_map, stage_first, stage_first,
      (D.map_lattice_eq_iff E hF 1 (Fin.last r) (Fin.last r)).mpr (by
        rwa [stage_last, stage_last])]
  rw [D.map_lattice_eq_iff E hF, ← (restrictScalars_injective R _ _).eq_iff,
    restrictScalars_map]
  exact (forall_map_eq_iff_surjective_subquotient h hD.flag.monotone h₀).mpr hs j

/-- Only residue-field tests on finitely many graded maps are required,
even if the coefficient ring is nonreduced. -/
theorem forall_map_lattice_eq_iff_surjective_lTensor_residueField :
    (∀ k j, (D.lattice k j).toSubmodule.map f = (E.lattice k j).toSubmodule) ↔
      ∀ (i : Fin r) (x : PrimeSpectrum R), Function.Surjective
        ((Subquotient.map (f.restrictScalars R) (h i.succ) (h i.castSucc)).lTensor
          x.asIdeal.ResidueField) := by
  rw [D.forall_map_lattice_eq_iff_surjective_subquotient E hF h]
  refine forall_congr' fun i ↦ ?_
  obtain ⟨_, _, hE⟩ := E.flag
  have := hE.flag.finite i
  exact LinearMap.surjective_iff_forall_surjective_lTensor_residueField _

end QPainleve.ToricQConnection.CyclicEndFlag
