/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.BaseChange
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Simultaneous
import QPainleve.LinearAlgebra.Pi.Span
import TauCeti.LinearAlgebra.Pi
import QPainleve.RingTheory.Pure.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Coefficient extension of a simultaneous Laurent bound

The target lattice is the power series span after changing coefficients.
Its preimage in the new space of sections is the ordinary coefficient
span of the old preimage. This uses no finiteness of the lattices or
injectivity of the expansion. For projective lattices the restriction
itself exhibits scalar extension.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti.LaurentSeries LinearMap Submodule

namespace IsBaseChange

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Finite ι]
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R R⟦X⟧ (M i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ i, Module S (N i)]
    [∀ i, Module R⟦X⟧ (N i)] [∀ i, Module S⟦X⟧ (N i)]
    [∀ i, IsScalarTower S S⟦X⟧ (N i)]
    [∀ i, IsScalarTower R⟦X⟧ S⟦X⟧ (N i)]
    {W W' : Type*} [AddCommGroup W] [Module R W] [AddCommMonoid W']
    [Module R W'] [Module S W'] [IsScalarTower R S W']
    {i : W →ₗ[R] W'} {f : ∀ a, M a →ₗ[R⟦X⟧] N a}
    {j : W →ₗ[R] ∀ a, M a} {j' : W' →ₗ[S] ∀ a, N a}
    {P : ∀ a, Submodule R⟦X⟧ (M a)} {Q : ∀ a, Submodule S⟦X⟧ (N a)}
    (hi : IsBaseChange S i) (hf : ∀ a, IsBaseChange S⟦X⟧ (f a))
    (h : ∀ w a, j' (i w) a = f a (j w a))
    (hz : (unitX : R⸨X⸩ˣ) • Set.range j = Set.range j)
    (hj : span R⸨X⸩ (Set.range j) = ⊤)
    (hp : ∀ a, span R⸨X⸩ (P a : Set (M a)) = ⊤)
    (hq : ∀ a, span S⟦X⟧ (f a '' P a) = Q a)

local notation "U" => Submodule.comap j (Submodule.pi Set.univ fun a ↦
  Submodule.restrictScalars R (P a))
local notation "V" => Submodule.comap j' (Submodule.pi Set.univ fun a ↦
  Submodule.restrictScalars S (Q a))

include hi hf h hz hj hp hq

/-- A simultaneous formal bound after extending the power series scalars
cuts out the span over the new coefficient ring. -/
theorem comap_pi_restrictScalars_eq_span_image :
    V = span S (i '' U) := by
  let L := Submodule.pi Set.univ P
  let g := LinearMap.pi fun a ↦ (f a).comp (proj a)
  have ht : Module.IsTorsion' ((∀ a, M a) ⧸ L) (Submonoid.powers (PowerSeries.X : R⟦X⟧)) := by
    rw [isTorsion'_quotient_iff, ← span_eq_top_iff_forall_exists_smul_mem
      (F := R⸨X⸩) (Submonoid.powers (PowerSeries.X : R⟦X⟧))]
    exact span_pi_eq_top hp
  have he : span S⟦X⟧ (g '' L) = Submodule.pi Set.univ Q := by
    rw [coe_pi]
    change span S⟦X⟧ (Pi.map (fun a ↦ ⇑(f a)) '' _) = _
    rw [Set.piMap_image_univ_pi, span_pi_of_zero_mem
      (A := fun a ↦ f a '' P a) (fun a ↦ ⟨0, (P a).zero_mem, map_zero (f a)⟩)]
    simp only [hq]
  have hc := (IsBaseChange.pi f hf).comap_span_image_eq_of_isTorsion'_X hi
    (j := j) (j' := j') (fun w ↦ funext (h w)) ht
    (range_sup_pi_restrictScalars_eq_top hz hj hp)
  rw [show span S⟦X⟧ (g '' L) = _ from he] at hc
  exact hc

/-- When the original lattices are projective, a map between the
constrained spaces induced by coefficient extension is a base change. -/
theorem restrict_comap_pi_of_projective [∀ a, Module.Projective R⟦X⟧ (P a)]
    {g : U →ₗ[R] V} (hg : ∀ w, (g w : W') = i w) :
    IsBaseChange S g := by
  have := projective_quotient_comap_pi_restrictScalars hz hj hp
  exact (restrict_iff_injective_and_injOn_and_eq_span hg).mpr
    ⟨(isPure_subtype_restrictScalars_of_flat_quotient U).lTensor_injective S,
      hi.liftBaseChange_injective.injOn, hi.comap_pi_restrictScalars_eq_span_image hf h hz hj hp hq⟩

end IsBaseChange
