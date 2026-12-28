/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Semilinear
public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Slope

/-! # Invariant submodules of cyclic endpoint blocks -/

public section

open scoped LaurentSeries
open TauCeti.LaurentSeries QPainleve.LaurentSeries

namespace QPainleve.EndpointBlock

variable {R : Type*} [CommRing R] [IsNoetherianRing R]
    {ι : Type*} [Finite ι] (m : ι → ℕ) [∀ i, NeZero (m i)]
    (p : Rˣ) (τ : ι → Rˣ) (a ℓ n : ι → ℤ)

private noncomputable def blockOperator (i : ι) :
    (ZMod (m i) → R⸨X⸩) →ₛₗ[(rescale p).toRingEquiv.toRingHom] (ZMod (m i) → R⸨X⸩) :=
    { toFun := frobenius (m i) p (τ i) (a i) (ℓ i) (n i)
      map_add' := map_add _
      map_smul' := frobenius_smul p (τ i) (a i) (ℓ i) (n i) }

/-- Projection onto any union of slope classes preserves a forward invariant
submodule of cyclic blocks, including blocks of equal slope. -/
theorem restrictProj_mem_of_frobenius_mapsTo
    {S : Submodule R⸨X⸩ (∀ i, ZMod (m i) → R⸨X⸩)}
    (hS : Set.MapsTo (fun (x : ∀ i, ZMod (m i) → R⸨X⸩) i ↦
      frobenius (m i) p (τ i) (a i) (ℓ i) (n i) (x i)) S S)
    (U : Set ℚ) [DecidablePred fun i ↦ (a i : ℚ) / m i ∈ U]
    {x : ∀ i, ZMod (m i) → R⸨X⸩} (hx : x ∈ S) :
    TauCeti.restrictProj R⸨X⸩ (fun i ↦ (a i : ℚ) / m i ∈ U) x ∈ S :=
  HasLatticeSlope.restrictProj_mem_of_mapsTo (F := blockOperator m p τ a ℓ n)
    (fun i ↦ hasLatticeSlope_frobenius (m := m i) p (τ i) (a i) (ℓ i) (n i)) hS U hx

/-- An invariant Laurent submodule of cyclic blocks with distinct slopes
is the product of its projections. Only the dilation is common to the blocks.
The constant weights can collide. -/
theorem eq_pi_of_frobenius_mapsTo (hne : Function.Injective fun i ↦ (a i : ℚ) / m i)
    {S : Submodule R⸨X⸩ (∀ i, ZMod (m i) → R⸨X⸩)}
    (hS : Set.MapsTo (fun (x : ∀ i, ZMod (m i) → R⸨X⸩) i ↦
      frobenius (m i) p (τ i) (a i) (ℓ i) (n i) (x i)) S S) :
    S = Submodule.pi Set.univ (fun i ↦ S.map (LinearMap.proj i)) := by
  exact HasLatticeSlope.eq_pi_of_mapsTo (F := blockOperator m p τ a ℓ n)
    (fun i ↦ hasLatticeSlope_frobenius (m := m i) p (τ i) (a i) (ℓ i) (n i)) hne hS

end QPainleve.EndpointBlock
