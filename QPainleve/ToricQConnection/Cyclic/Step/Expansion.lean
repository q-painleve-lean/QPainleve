/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Cyclic.Step.Shift
public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
public import QPainleve.RingTheory.LaurentSeries.ScalarTower
public import TauCeti.Algebra.Module.ProjectiveLattice
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Semilinear.Projection
import QPainleve.Logic.Predicate
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Cyclic steps detected on uncompleted torus sections

A test on torus sections produces the rescaled operator on a quotient
of a punctured expansion. The two shift formulas on the preimages
then force the turn and parameter identities on every cut.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable (q : Rˣ) (i : Fin 2) {M : (projectiveLine R).Modules}

local notation "τ₀" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "p" => ite (i = 0) q q⁻¹


attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
attribute [local instance] isScalarTower_of_powerSeries

variable {A : Type*} [AddCommGroup A] [Module R A] [Module R⟦X⟧ A] [Module R⸨X⸩ A]
    [IsScalarTower R R⟦X⟧ A] [IsScalarTower R⟦X⟧ R⸨X⸩ A]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    (L : ℤ → ProjectiveLattice R⟦X⟧ R⸨X⸩ A) {m : ℕ} {a : ℤ}

local notation "j" => π ∘ torusExpansion R M i
local notation "z" => coordinate R A
local notation "cut(" n ")" =>
  Submodule.restrictScalars R (ProjectiveLattice.toSubmodule (L n))

private theorem variable_apply (x : Γ(M, U)) :
    j (torusCoordinateAlgEquiv R i (T 1) • x) = z (j x) := by
  rw [Function.comp_apply, Function.comp_apply, torusExpansion_T_smul, zpow_one,
    coordinate_apply, Units.smul_def, _root_.map_smul]
  rfl

include hp in
/-- There is a unique semilinear shift on the projected factor.
It carries all cuts by the prescribed degree and is expressed over
the base ring so it can be used in the cyclic flag equations. -/
theorem existsUnique_semiconj_of_torusExpansion
    (g : Γ(M, U) →ₛₗ[τ₀] Γ(M, U)) (hg : Function.Surjective g)
    (h : ∀ n x, j x ∈ L n ↔ j (g x) ∈ L (n + a)) :
    ∃! F : A ≃ₗ[R] A, (∀ c : R⸨X⸩, ∀ x, F (c • x) = TauCeti.LaurentSeries.rescale p c • F x) ∧
      Function.Semiconj j g F ∧ ∀ n, F • cut(n) = cut(n + a) := by
  have hs (n : ℤ) := (IsAdicComplete.of_finite_projective
    (Ideal.span {(PowerSeries.X : R⟦X⟧)}) (L n).toSubmodule).toIsHausdorff
  have ht (n : ℤ) := (forall_mem_iff_semilinearTorusExpansion_iff_existsUnique
    R q i hp π (L n).span_eq_top (hs (n + a)) hp (hs n) g hg).mp (h n)
  obtain ⟨e, ⟨he, he'⟩, _⟩ := existsUnique_forall_of_subsingleton
    (fun _ _ h₁ h₂ ↦ LinearEquiv.toLinearMap_injective
      ((LinearMap.cancel_right hp).mp (h₁.trans h₂.symm))) (fun n ↦ (ht n).exists)
  let F : A ≃ₗ[R] A := { e.toAddEquiv with
    map_smul' := e.toLinearMap.map_smulₛₗ_of_tower_of_map_algebraMap
      (τ := RingHom.id R) (fun c ↦ by
        rw [TauCeti.LaurentSeries.algebraMap_eq_C]
        exact TauCeti.LaurentSeries.rescale_C p c) }
  have hF (c : R⸨X⸩) (x : A) : F (c • x) = TauCeti.LaurentSeries.rescale p c • F x :=
    e.map_smulₛₗ c x
  have hc : Function.Semiconj j g F :=
    (comp_semilinearTorusExpansion_eq_iff R q i g e.toLinearMap π π).mp he.symm
  refine ⟨F, ⟨hF, hc, ?_⟩, fun _ h ↦ eq_of_semiconj_torusExpansion R q i hp g h.1 hF h.2.1 hc⟩
  intro n
  apply SetLike.coe_injective
  rw [coe_pointwise_smul, ← Set.image_smul]
  exact (he' n).image_eq

include hp in
/-- The two shift formulas on the preimages are equivalent to a unique
semilinear operator giving a cyclic step and generating the entire chain.
The origin and Bézout coefficients are arbitrary. -/
theorem forall_mem_torusExpansion_iff_existsUnique_hasCyclicStep
    (g : Γ(M, U) →ₛₗ[τ₀] Γ(M, U)) (hg : Function.Surjective g) (ha : Antitone L)
    {u v : ℤ} (hb : (m : ℤ) * u + a * v = 1) (k : ℤ) :
    ((∀ n x, j x ∈ L n ↔ j (torusCoordinateAlgEquiv R i (T 1) • x) ∈ L (n + m)) ∧
      ∀ n x, j x ∈ L n ↔ j (g x) ∈ L (n + a)) ↔
      ∃! F : A ≃ₗ[R] A, (∀ c : R⸨X⸩, ∀ x, F (c • x) = TauCeti.LaurentSeries.rescale p c • F x) ∧
        Function.Semiconj j g F ∧ HasCyclicStep z F m a u v cut(k) ∧
        ∀ t : ℤ, (z ^ u * F ^ v) ^ t • cut(k) = cut(k + t) := by
  have recover (F : A ≃ₗ[R] A)
      (hs : ∀ c : R⸨X⸩, ∀ x, F (c • x) = TauCeti.LaurentSeries.rescale p c • F x)
      (hc : HasCyclicStep z F m a u v cut(k))
      (ht : ∀ t : ℤ, (z ^ u * F ^ v) ^ t • cut(k) = cut(k + t)) :=
    hc.smul_eq_of_parameter_zpow (L := fun l ↦ cut(l)) (k := k)
      (LinearEquiv.smulOfUnit_commute p z) (LinearEquiv.smulOfUnit_commute p F)
      (mul_coordinate hs) (smulOfUnit_smul p _) ht
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨F, ⟨hs, hc, hF⟩, hu⟩ := existsUnique_semiconj_of_torusExpansion R q i hp L g hg h
    have hz (n : ℤ) : z • cut(n) = cut(n + m) := by
      apply SetLike.coe_injective
      rw [coe_pointwise_smul, ← Set.image_smul]
      simp only [LinearEquiv.smul_def, coordinate_apply, Set.image_smul]
      exact unitX_smul_eq_of_torusExpansion R i hp (L n).span_eq_top
        (L (n + m)).toSubmodule (hx n)
    have hanti : Antitone (fun l ↦ cut(l)) :=
      fun _ _ hle ↦ restrictScalars_mono R
        (ProjectiveLattice.toSubmodule_le_toSubmodule.mpr (ha hle))
    refine ⟨F, ⟨hs, hc, hasCyclicStep_of_shift hz hF hb hanti k,
      fun t ↦ parameter_zpow_smul_eq_add_of_shift hz hF hb t k⟩, ?_⟩
    rintro G ⟨hs', hc', hG, ht⟩
    exact hu G ⟨hs', hc', (recover G hs' hG ht).2⟩
  · rintro ⟨F, ⟨hs, hc, hF, ht⟩, _⟩
    obtain ⟨hz, hf⟩ := recover F hs hF ht
    constructor
    · intro n x
      rw [variable_apply R i]
      change j x ∈ cut(n) ↔ z • j x ∈ cut(n + m)
      rw [← hz]
      exact Set.smul_mem_smul_set_iff.symm
    · intro n x
      rw [hc x]
      change j x ∈ cut(n) ↔ F • j x ∈ cut(n + a)
      rw [← hf]
      exact Set.smul_mem_smul_set_iff.symm

end QPainleve.ToricQConnection
