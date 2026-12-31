/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Lifting
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Separation
import QPainleve.RingTheory.Localization.Away.Diagonal

/-! # The obstruction to approximation at one Laurent end

For finite lattices over a Noetherian base, simultaneous lifting of
principal parts depends only on the series span. If there is a common
surjective shift on sections, failure forces an infinite obstruction.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open LinearMap Function TauCeti.LaurentSeries

namespace Submodule

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⸨X⸩ (M i)] [∀ i, Module R⟦X⟧ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ i, Module R (M i)] [∀ i, IsScalarTower R R⸨X⸩ (M i)]
    {W : Type*} [AddCommGroup W] [Module R W]
    {P : ι → Submodule R W} {L : ∀ i, Submodule R⟦X⟧ (M i)}
    {f : W →ₗ[R] ∀ i, M i} (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hfg : ∀ i, (L i).FG) (hp : ∀ i w, w ∈ P i ↔ f w i ∈ L i)
    (hL : ∀ i w, f w i ∈ span R⸨X⸩ (L i : Set (M i)))

local notation "V" => (span R⸨X⸩ (Set.range f))
local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ (P i))

variable [IsNoetherianRing R]

include hz hfg hp hL in
/-- Surjectivity for the induced quotients is equivalent to independent
variation of the coordinates in the series span of the expansions. -/
theorem surjective_pi_mkQ_iff_span_eq_pi_map_proj :
    Surjective Δ ↔ V = pi Set.univ (fun i ↦ Submodule.map (proj i) V) :=
  ⟨span_eq_pi_map_proj_of_surjective_pi_mkQ hz hfg (fun i w ↦ (hp i w).mp),
    surjective_pi_mkQ_of_span_eq_pi_map_proj hz hL (fun i w ↦ (hp i w).mpr)⟩

include hfg hp hL in
/-- With a surjective shift, a nonsplit span gives a cokernel which
is not finitely generated over the coefficient ring. -/
theorem finite_cokernel_pi_mkQ_iff_span_eq_pi_map_proj
    {g : W →ₗ[R] W} (hg : Surjective g)
    (he : ∀ w, f (g w) = (unitX : R⸨X⸩ˣ) • f w) :
    Module.Finite R ((∀ i, W ⧸ P i) ⧸ LinearMap.range Δ) ↔
      V = pi Set.univ (fun i ↦ Submodule.map (proj i) V) := by
  have hu : (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) = algebraMap R⟦X⟧ R⸨X⸩ PowerSeries.X :=
    congrArg Units.val algebraMap_isUnit_X_unit_eq_unitX.symm
  have he' (w : W) (i : ι) : f (g w) i = (PowerSeries.X : R⟦X⟧) • f w i := by
    rw [he, Pi.smul_apply, Units.smul_def, hu, algebraMap_smul]
  rw [finite_cokernel_pi_mkQ_iff_surjective_of_localization f hg he' hp hL]
  refine surjective_pi_mkQ_iff_span_eq_pi_map_proj ?_ hfg hp hL
  rw [Set.smul_set_range, ← funext he]
  exact hg.range_comp f

end Submodule
