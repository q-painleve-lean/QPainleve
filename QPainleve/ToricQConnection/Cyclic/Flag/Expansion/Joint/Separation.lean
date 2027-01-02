/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint.Basic
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Separation
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Tensor
import TauCeti.LinearAlgebra.LinearMap.Fiber
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Joint separation by cyclic flags in a Laurent expansion

The degrees need only be unbounded on each individual ray. The flag
positions can vary freely, and there need not be a common index at
which all the bounds are deep.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries LaurentPolynomial Pointwise
open Submodule TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R : Type*} [CommRing R]
    {ι : Type*} {A : ι → Type*} [∀ a, AddCommGroup (A a)] [∀ a, Module R (A a)]
    [∀ a, Module R⟦X⟧ (A a)] [∀ a, Module R⸨X⸩ (A a)]
    [∀ a, IsScalarTower R R⟦X⟧ (A a)] [∀ a, IsScalarTower R⟦X⟧ R⸨X⸩ (A a)]
    {p : ι → Rˣ} {F : ∀ a, A a ≃ₗ[R] A a} {m r : ι → ℕ} {b : ι → ℤ}
    {t : ∀ a, Fin (r a) → R} {d : ∀ a, Fin (r a) → ℕ}
    {L : ∀ a, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A a)}
    (D : ∀ a, CyclicEndFlag (p a) (F a) (m a) (b a) (t a) (d a) (L a))
    {W : Type*} [AddCommMonoid W] [Module R W] [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]
    [∀ a, Module R[T;T⁻¹] (A a)] [∀ a, IsScalarTower R R[T;T⁻¹] (A a)]
    [∀ a, IsScalarTower R[T;T⁻¹] R⸨X⸩ (A a)]
    {f : W →ₗ[R[T;T⁻¹]] ∀ a, A a} (hf : IsBaseChange R⸨X⸩ f)
    [Finite ι] [Module.Projective R[T;T⁻¹] W]

local notation "expn" => LinearMap.restrictScalars R f
local notation "cut(" k "," j ")" => jointPreimage D (expn) k j

include hf

/-- Independently unbounded degrees on all rays separate tensors over
an arbitrary coefficient module. -/
theorem iInf_range_lTensor_jointPreimage_eq_bot_of_isBaseChange
    {κ : Type*} (k : κ → ι → ℤ) (j : κ → ∀ a, Fin (r a + 1))
    (hk : ∀ a (n : ℤ), ∃ t, n ≤ k t a) (V : Type*) [AddCommMonoid V] [Module R V] :
    ⨅ t, LinearMap.range ((cut((k t),(j t))).subtype.lTensor V) = ⊥ := by
  have hc (a : ι) (n : ℤ) : ∃ t, ∀ x ∈ cut((k t),(j t)),
      (expn) x a ∈ (unitX : R⸨X⸩ˣ) ^ n • (L a).toSubmodule := by
    obtain ⟨t, ht⟩ := hk a (m a * n)
    refine ⟨t, fun x hx ↦ ?_⟩
    have hu := (D a).lattice_right_monotone (k t a) (Fin.le_last (j t a))
      ((mem_jointPreimage D (expn)).mp hx a)
    have hv := (D a).lattice_left_antitone (Fin.last (r a)) ht hu
    have he := (D a).lattice_add_mul_period 0 n (Fin.last (r a))
    rw [zero_add, lattice_zero, stage_last] at he
    exact he ▸ hv
  have he := hf.iInf_iInf_range_lTensor_eq_bot_of_laurentSeries
    (L := fun a ↦ (L a).toSubmodule) (fun a ↦ Module.Finite.iff_fg.mp inferInstance)
    (J := fun _ ↦ κ) (fun _ t ↦ cut((k t),(j t))) hc V
  exact eq_bot_iff.mpr (he ▸ (le_iInf fun _ ↦ le_rfl))

/-- The cuts separate after extension to any coefficient algebra. -/
theorem iInf_baseChange_jointPreimage_eq_bot_of_isBaseChange
    {κ : Type*} (k : κ → ι → ℤ) (j : κ → ∀ a, Fin (r a + 1))
    (hk : ∀ a (n : ℤ), ∃ t, n ≤ k t a) (S : Type*) [Semiring S] [Algebra R S] :
    ⨅ t, (cut((k t),(j t))).baseChange S = ⊥ := by
  rw [← Submodule.restrictScalars_eq_bot_iff R, restrictScalars_iInf]
  exact iInf_range_lTensor_jointPreimage_eq_bot_of_isBaseChange D hf k j hk S

local notation "lat(" a "," k "," j ")" => Submodule.restrictScalars R
  (ProjectiveLattice.toSubmodule (lattice (D a) (k a) (j a)))
local notation "sp(" k "," j ")" => fun a ↦
  ProjectiveLattice.span_eq_top (lattice (D a) (k a) (j a))
local notation "pr(" a ")" => LinearMap.comp (LinearMap.proj a) (expn)
local notation "tests(" S "," k "," j ")" => LinearMap.pi fun a ↦
  Submodule.mkQ (Submodule.baseChange S lat(a,k,j)) ∘ₗ LinearMap.baseChange S pr(a)

/-- The extended tests on a projective Laurent module are jointly injective. -/
theorem injective_pi_pi_mkQ_baseChange_of_isBaseChange
    {κ : Type*} (k : κ → ι → ℤ) (j : κ → ∀ a, Fin (r a + 1))
    (hk : ∀ a (n : ℤ), ∃ t, n ≤ k t a) (S : Type*) [Ring S] [Algebra R S] :
    Function.Injective (LinearMap.pi fun t ↦ tests(S,(k t),(j t))) := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup R
  have hz : (unitX : R⸨X⸩ˣ) • Set.range (expn) = Set.range (expn) :=
    ((LinearMap.range f).restrictScalars R).exists_restrictScalars_laurentPolynomial_iff.mp
      ⟨_, rfl⟩
  have h : LinearMap.ker (LinearMap.pi fun t ↦ tests(S,(k t),(j t))) = ⊥ := by
    rw [LinearMap.ker_pi]
    refine Eq.trans (iInf_congr fun t ↦ ?_)
      (iInf_baseChange_jointPreimage_eq_bot_of_isBaseChange D hf k j hk S)
    rw [jointPreimage_def]
    exact ker_pi_mkQ_comp_proj_baseChange (f := expn) hz hf.span_range_eq_top
      sp((k t),(j t)) S
  exact (LinearMap.ker_eq_bot_iff_injective_of_addCommMonoid _).mp h

end QPainleve.ToricQConnection.CyclicEndFlag
