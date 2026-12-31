/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Contracting
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.LinearAlgebra.Pi.Span
import QPainleve.RingTheory.AdicCompletion.Separated
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! # Simultaneous principal parts force the series span to split

Scale independent representatives by negative powers of the variable.
One simultaneous lift at the fixed precision gives approximations to
every order after rescaling. In the quotient by the series span the
image of the product lattice is separated.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open LinearMap Function TauCeti.LaurentSeries

namespace Submodule

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⸨X⸩ (M i)] [∀ i, Module R⟦X⟧ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ i, Module R (M i)] {W : Type*} [AddCommGroup W] [Module R W]
    {P : ι → Submodule R W} {L : ∀ i, Submodule R⟦X⟧ (M i)}
    {f : W →ₗ[R] ∀ i, M i} (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)

local notation "V" => (span R⸨X⸩ (Set.range f))
local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ (P i))

include hz in
/-- Surjectivity for a single choice of bounds forces splitting. The
bounds only have to imply membership in the given finite lattices. -/
theorem span_eq_pi_map_proj_of_surjective_pi_mkQ [IsNoetherianRing R]
    (hL : ∀ i, (L i).FG) (hp : ∀ i, ∀ w ∈ P i, f w i ∈ L i)
    (hs : Surjective Δ) :
    V = pi Set.univ (fun i ↦ Submodule.map (proj i) V) := by
  let B := pi Set.univ L
  have ht := Module.Finite.iff_fg.mpr ((fg_pi hL).map ((Submodule.mkQ V).restrictScalars R⟦X⟧))
  have hu : (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) = algebraMap R⟦X⟧ R⸨X⸩ PowerSeries.X :=
    congrArg Units.val algebraMap_isUnit_X_unit_eq_unitX.symm
  refine (span_eq_pi_map_proj_iff (A := Set.range f) ⟨0, map_zero _⟩).mpr fun x hx ↦ ?_
  refine mem_of_forall_exists_sub_mem_zpow_smul hu (L := B)
    (IsHausdorff.of_le_jacobson _ _ (IsAdicComplete.le_jacobson _)) fun n ↦ ?_
  let z := (unitX : R⸨X⸩ˣ) ^ n
  have hz' := Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.mpr hz) n
  have lift (i : ι) : ∃ w, f w i = z⁻¹ • x i := by
    obtain ⟨y, hy, hyi⟩ := hx i
    obtain ⟨w, hw⟩ : z⁻¹ • y ∈ Set.range f :=
      (MulAction.mem_stabilizer_set.mp (Subgroup.inv_mem _ hz') y).mpr hy
    exact ⟨w, by rw [hw, ← hyi]; rfl⟩
  choose w hw using lift
  obtain ⟨y, hy⟩ := (surjective_pi_mkQ_iff_exists_sub_mem P).mp hs w
  refine ⟨z • f y, Submodule.smul_mem V z.val (subset_span (Set.mem_range_self y)), ?_⟩
  apply (mem_pointwise_smul_iff_inv_smul_mem (g := z) (N := B)).mpr
  rw [smul_sub, inv_smul_smul]
  apply mem_pi.mpr
  intro i _
  have h := hp i _ (hy i)
  rw [map_sub, Pi.sub_apply, hw] at h
  exact h

end Submodule
