/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Tensor
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite

/-! # Base change of simultaneous cyclic flag bounds -/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise TensorProduct
open TauCeti TauCeti.LaurentSeries Submodule Module

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))

local notation "lat(" i "," k "," j ")" => ProjectiveLattice.toSubmodule
  (lattice (D i) (k i) (j i))
local notation "step(" i "," k "," j ")" => Submodule.restrictScalars R lat(i,k,j)

open QPainleve.LaurentSeries

variable {W : Type*} [AddCommGroup W] [Module R W] {f : W →ₗ[R] ∀ i, M i} [Finite ι]
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    (k : ι → ℤ) (j : ∀ i, Fin (r i + 1))

local notation "row(" i "," k "," j ")" => Submodule.comap
  (LinearMap.comp (LinearMap.proj i) f) step(i,k,j)

local notation "sp" => fun i ↦ ProjectiveLattice.span_eq_top (lattice (D i) (k i) (j i))

include hz hf

/-- All the local classes can be prescribed by one section. -/
theorem surjective_local_reduction :
    Function.Surjective (LinearMap.pi fun i ↦ Submodule.mkQ step(i,k,j) ∘ₗ
      (LinearMap.proj i ∘ₗ f)) :=
  LinearMap.surjective_pi_mkQ_comp_proj_of_span_eq_top hz hf sp

/-- The simultaneous cyclic cut is pure in the section module. -/
theorem isPure_subtype_jointPreimage : (jointPreimage D f k j).subtype.IsPure := by
  rw [jointPreimage_def]
  exact isPure_subtype_comap_pi_restrictScalars hz hf sp

/-- Arbitrary tensor factors preserve the intersection as an image. -/
theorem range_lTensor_jointPreimage (V : Type*) [AddCommMonoid V] [Module R V] :
    LinearMap.range ((jointPreimage D f k j).subtype.lTensor V) =
      ⨅ i, LinearMap.range ((row(i,k,j)).subtype.lTensor V) := by
  rw [jointPreimage_def]
  exact range_lTensor_comap_pi_restrictScalars hz hf sp V

variable (S : Type*) [Ring S] [Algebra R S]

/-- Scalar extension commutes with the intersection of the tests. -/
theorem baseChange_jointPreimage :
    (jointPreimage D f k j).baseChange S = ⨅ i, (row(i,k,j)).baseChange S :=
  baseChange_eq_iInf_of_range_lTensor_eq_iInf (range_lTensor_jointPreimage D hz hf k j S)

end QPainleve.ToricQConnection.CyclicEndFlag
