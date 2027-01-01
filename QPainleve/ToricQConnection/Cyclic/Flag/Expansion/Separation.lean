/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Splitting
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.JointSeparation
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Tensor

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

variable {π} (hp : Function.Bijective π)

/-- Laurent polynomials act on each expansion factor through the Laurent series ring. -/
local instance laurentFactor (a : ι) : Module R[T;T⁻¹] (A a) :=
  Module.compHom (A a) (algebraMap R[T;T⁻¹] R⸨X⸩)

local instance laurentTower (a : ι) : IsScalarTower R[T;T⁻¹] R⸨X⸩ (A a) :=
  IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ (A a)

local instance coefficientTower (a : ι) : IsScalarTower R R[T;T⁻¹] (A a) :=
  IsScalarTower.to₁₂₄ R R[T;T⁻¹] R⸨X⸩ (A a)

include hp

private theorem exists_laurentExpansion :
    letI := laurentModuleAt R M i
    letI := sectionsBaseModule R M U
    letI := isScalarTower_laurentModule R M i
    ∃ f : Γ(M, U) →ₗ[R[T;T⁻¹]] ∀ a, A a,
      IsBaseChange R⸨X⸩ f ∧ expn = f.restrictScalars R := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  let f := (π.restrictScalars R[T;T⁻¹]).comp (torusExpansion R M i)
  refine ⟨f, ((isBaseChange_torusExpansion R M i).bijective_iff_of_comp_eq π
    (g := f) (fun _ ↦ rfl)).mp hp, ?_⟩
  exact LinearMap.ext fun x ↦ torusExpansionComponents_apply R i π x

variable [Finite ι]

/-- Independently unbounded degrees on all the rays at one end suffice
to separate sections with arbitrary module coefficients. -/
theorem iInf_range_lTensor_jointPreimage_eq_bot
    (hm : letI := laurentModuleAt R M i
      Module.Projective R[T;T⁻¹] Γ(M, U))
    {κ : Type*} (k : κ → ι → ℤ) (j : κ → ∀ a, Fin (r a + 1))
    (hk : ∀ a (n : ℤ), ∃ t, n ≤ k t a) (V : Type*) [AddCommMonoid V] [Module R V] :
    letI := sectionsBaseModule R M U
    ⨅ t, LinearMap.range ((cut((k t),(j t))).subtype.lTensor V) = ⊥ := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have : Module.Projective R[T;T⁻¹] Γ(M, U) := hm
  obtain ⟨f, hf, he⟩ := exists_laurentExpansion R i hp
  rw [he]
  exact iInf_range_lTensor_jointPreimage_eq_bot_of_isBaseChange D hf k j hk V

/-- The same tests separate the extended sections over every
coefficient algebra, with no flatness assumption. -/
theorem iInf_baseChange_jointPreimage_eq_bot
    (hm : letI := laurentModuleAt R M i
      Module.Projective R[T;T⁻¹] Γ(M, U))
    {κ : Type*} (k : κ → ι → ℤ) (j : κ → ∀ a, Fin (r a + 1))
    (hk : ∀ a (n : ℤ), ∃ t, n ≤ k t a) (S : Type*) [Semiring S] [Algebra R S] :
    letI := sectionsBaseModule R M U
    ⨅ t, (cut((k t),(j t))).baseChange S = ⊥ := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have : Module.Projective R[T;T⁻¹] Γ(M, U) := hm
  obtain ⟨f, hf, he⟩ := exists_laurentExpansion R i hp
  rw [he]
  exact iInf_baseChange_jointPreimage_eq_bot_of_isBaseChange D hf k j hk S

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
  rw [jointPreimage_def]
  exact ker_pi_mkQ_comp_proj_baseChange (f := expn)
    (unitX_smul_range_torusExpansionComponents R i π)
    ((span_range_torusExpansionComponents R i π).trans (LinearMap.range_eq_top.mpr hs))
    sp(k,j) S

omit hp in
/-- At each fixed index the individual classes still admit a common
representative in the extended module of torus sections. -/
theorem surjective_pi_mkQ_baseChange_torusExpansion (hs : Function.Surjective π)
    (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) (S : Type*) [Ring S] [Algebra R S] :
    letI := sectionsBaseModule R M U
    Function.Surjective (tests(S,k,j)) := by
  let := sectionsBaseModule R M U
  exact surjective_pi_mkQ_comp_proj_baseChange (f := expn)
    (unitX_smul_range_torusExpansionComponents R i π)
    ((span_range_torusExpansionComponents R i π).trans (LinearMap.range_eq_top.mpr hs))
    sp(k,j) S

/-- After arbitrary scalar extension, all principal-part tests on
one end together give an injective map. -/
theorem injective_pi_pi_mkQ_baseChange_torusExpansion
    (hm : letI := laurentModuleAt R M i
      Module.Projective R[T;T⁻¹] Γ(M, U))
    {κ : Type*} (k : κ → ι → ℤ) (j : κ → ∀ a, Fin (r a + 1))
    (hk : ∀ a (n : ℤ), ∃ t, n ≤ k t a) (S : Type*) [Ring S] [Algebra R S] :
    letI := sectionsBaseModule R M U
    Function.Injective (LinearMap.pi fun t ↦ tests(S,(k t),(j t))) := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have : Module.Projective R[T;T⁻¹] Γ(M, U) := hm
  obtain ⟨f, hf, he⟩ := exists_laurentExpansion R i hp
  rw [he]
  exact injective_pi_pi_mkQ_baseChange_of_isBaseChange D hf k j hk S

end QPainleve.ToricQConnection.CyclicEndFlag
