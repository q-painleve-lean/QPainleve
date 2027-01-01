/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Splitting
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Simultaneous
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import QPainleve.LinearAlgebra.Pi.Basic

/-!
# Universal separation by the cyclic flags at a single end

The degrees in a family of simultaneous cuts need only be unbounded
above on each individual ray. In particular there need not be a
common index at which all the bounds are deep. The flag positions can
vary freely.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct Pointwise
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable (R : Type u) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable {M : (projectiveLine R).Modules} (i : Fin 2)
    {ι : Type*} {A : ι → Type*} [∀ a, AddCommGroup (A a)] [∀ a, Module R (A a)]
    [∀ a, Module R⟦X⟧ (A a)] [∀ a, Module R⸨X⸩ (A a)]
    [∀ a, IsScalarTower R R⟦X⟧ (A a)] [∀ a, IsScalarTower R⟦X⟧ R⸨X⸩ (A a)]
    {p : ι → Rˣ} {F : ∀ a, A a ≃ₗ[R] A a} {m r : ι → ℕ} {b : ι → ℤ}
    {t : ∀ a, Fin (r a) → R} {d : ∀ a, Fin (r a) → ℕ}
    {L : ∀ a, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A a)}
    (D : ∀ a, CyclicEndFlag (p a) (F a) (m a) (b a) (t a) (d a) (L a))
    (π : torusExpansionModule R M i →ₗ[R⸨X⸩] ∀ a, A a)

local instance towerLaurentFactor (a : ι) : IsScalarTower R R⸨X⸩ (A a) :=
  .to₁₃₄ R R⟦X⟧ R⸨X⸩ (A a)

local notation "expn" => torusExpansionComponents R i π
local notation "cut(" k "," j ")" => jointPreimage D (expn) k j

variable {π} [Finite ι] (hp : Function.Bijective π)

include hp

/-- Independently unbounded degrees on all the rays at one end suffice
to separate sections with arbitrary module coefficients. -/
theorem iInf_range_lTensor_jointPreimage_eq_bot
    (hm : letI := laurentModuleAt R M i
      Module.Projective R[T;T⁻¹] Γ(M, U))
    {κ : Type*} (k : κ → ι → ℤ) (j : κ → ∀ a, Fin (r a + 1))
    (hk : ∀ a (n : ℤ), ∃ t, n ≤ k t a) (V : Type*) [AddCommMonoid V] [Module R V] :
    letI := sectionsBaseModule R M U
    ⨅ t, LinearMap.range ((cut((k t),(j t))).subtype.lTensor V) = ⊥ := by
  let := sectionsBaseModule R M U
  have hc (a : ι) (n : ℤ) : ∃ t, ∀ x ∈ cut((k t),(j t)),
      (expn) x a ∈ (unitX : R⸨X⸩ˣ) ^ n • (L a).toSubmodule := by
    obtain ⟨t, ht⟩ := hk a (m a * n)
    refine ⟨t, fun x hx ↦ ?_⟩
    have hu := (D a).lattice_right_monotone (k t a) (Fin.le_last (j t a))
      ((mem_jointPreimage D (expn)).mp hx a)
    have hv := (D a).lattice_left_antitone (Fin.last (r a)) ht hu
    have he := (D a).translate_eq 0 (Fin.last (r a)) n 0
    rw [lattice_zero, stage_last, zpow_zero, mul_one, mul_zero, add_zero, zero_add,
      smul_restrictScalars_of_forall (coordinate R (A a) ^ n) ((unitX : R⸨X⸩ˣ) ^ n)
        (coordinate_zpow_apply n)] at he
    exact (show (expn) x a ∈ ((unitX : R⸨X⸩ˣ) ^ n • (L a).toSubmodule).restrictScalars R
      from he.symm ▸ hv)
  have he := iInf_iInf_range_lTensor_eq_bot_of_torusExpansion R i hm hp
    (L := fun a ↦ (L a).toSubmodule) (fun a ↦ Module.Finite.iff_fg.mp inferInstance)
    (K := fun _ ↦ κ) (fun _ t ↦ cut((k t),(j t))) hc V
  exact eq_bot_iff.mpr (he ▸ (le_iInf fun _ ↦ le_rfl))

/-- The same tests separate the extended sections over every
coefficient algebra, with no flatness assumption. -/
theorem iInf_baseChange_jointPreimage_eq_bot
    (hm : letI := laurentModuleAt R M i
      Module.Projective R[T;T⁻¹] Γ(M, U))
    {κ : Type*} (k : κ → ι → ℤ) (j : κ → ∀ a, Fin (r a + 1))
    (hk : ∀ a (n : ℤ), ∃ t, n ≤ k t a) (S : Type*) [Semiring S] [Algebra R S] :
    letI := sectionsBaseModule R M U
    ⨅ t, (cut((k t),(j t))).baseChange S = ⊥ := by
  let := sectionsBaseModule R M U
  apply eq_bot_iff.mpr
  intro x hx
  rw [mem_bot, ← Submodule.mem_bot R, ← iInf_range_lTensor_jointPreimage_eq_bot R i D hp hm
    k j hk S]
  simp only [mem_iInf] at hx ⊢
  exact hx

local notation "lat(" a "," k "," j ")" => Submodule.restrictScalars R
  (ProjectiveLattice.toSubmodule (lattice (D a) (k a) (j a)))
local notation "sp(" k "," j ")" => fun a ↦
  ProjectiveLattice.span_eq_top (lattice (D a) (k a) (j a))
local notation "pr(" a ")" => LinearMap.comp (LinearMap.proj a) (expn)
local notation "tests(" S "," k "," j ")" => LinearMap.pi fun a ↦
  Submodule.mkQ (Submodule.baseChange S lat(a,k,j)) ∘ₗ LinearMap.baseChange S pr(a)

omit hp in
/-- At one cut, the extended tests on sections have kernel the
extension of the joint cut. The target uses the scalar extensions of
the original formal modules and lattice denominators. -/
theorem ker_pi_mkQ_baseChange_torusExpansion (hs : Function.Surjective π)
    (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) (S : Type*) [Ring S] [Algebra R S] :
    letI := sectionsBaseModule R M U
    LinearMap.ker (tests(S,k,j)) = (cut(k,j)).baseChange S := by
  let := sectionsBaseModule R M U
  have hz := unitX_smul_range_torusExpansionComponents R i π
  have hf := (span_range_torusExpansionComponents R i π).trans (LinearMap.range_eq_top.mpr hs)
  rw [ker_pi_mkQ_comp_baseChange S _
    (LinearMap.surjective_pi_mkQ_comp_proj_of_span_eq_top hz hf sp(k,j)),
    jointPreimage_def, Submodule.comap_pi_eq_iInf]
  simp only [LinearMap.ker_pi, LinearMap.ker_comp, Submodule.ker_mkQ]

omit hp in
/-- At each fixed index the individual classes still admit a common
representative in the extended module of torus sections. -/
theorem surjective_pi_mkQ_baseChange_torusExpansion (hs : Function.Surjective π)
    (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) (S : Type*) [Ring S] [Algebra R S] :
    letI := sectionsBaseModule R M U
    Function.Surjective (tests(S,k,j)) := by
  let := sectionsBaseModule R M U
  apply Submodule.surjective_pi_mkQ_comp_baseChange
  exact LinearMap.surjective_pi_mkQ_comp_proj_of_span_eq_top
    (unitX_smul_range_torusExpansionComponents R i π)
    ((span_range_torusExpansionComponents R i π).trans (LinearMap.range_eq_top.mpr hs))
    sp(k,j)

/-- After arbitrary scalar extension, all principal-part tests on
one end together give an injective map. -/
theorem injective_pi_pi_mkQ_baseChange_torusExpansion
    (hm : letI := laurentModuleAt R M i
      Module.Projective R[T;T⁻¹] Γ(M, U))
    {κ : Type*} (k : κ → ι → ℤ) (j : κ → ∀ a, Fin (r a + 1))
    (hk : ∀ a (n : ℤ), ∃ t, n ≤ k t a) (S : Type*) [Ring S] [Algebra R S] :
    letI := sectionsBaseModule R M U
    Function.Injective (LinearMap.pi fun t ↦ tests(S,(k t),(j t))) := by
  let := sectionsBaseModule R M U
  have h : LinearMap.ker (LinearMap.pi fun t ↦ tests(S,(k t),(j t))) = ⊥ := by
    rw [LinearMap.ker_pi]
    exact (iInf_congr fun t ↦ ker_pi_mkQ_baseChange_torusExpansion R i D hp.2 (k t) (j t) S).trans
      (iInf_baseChange_jointPreimage_eq_bot R i D hp hm k j hk S)
  exact (injective_iff_map_eq_zero _).mpr (LinearMap.ker_eq_bot'.mp h)

end QPainleve.ToricQConnection.CyclicEndFlag
