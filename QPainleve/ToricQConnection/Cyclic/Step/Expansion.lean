/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step.Basic
public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Projection
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Semilinear.Projection
import TauCeti.Algebra.Group.Action.Pow

/-!
# Cyclic steps detected on uncompleted torus sections

Two shift tests on torus sections and a single inclusion at the origin
reconstruct a cyclic step for a family of spanning, separated submodules
in a quotient of the punctured expansion.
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
    (L : ℤ → Submodule R⟦X⟧ A)
    (hspan : ∀ n, span R⸨X⸩ (L n : Set A) = ⊤)
    {m : ℕ} {a : ℤ}

local notation "j" => π ∘ torusExpansion R M i
local notation "z" => coordinate R A
local notation "cut(" n ")" => Submodule.restrictScalars R (L n)

include hp hspan in
/-- The two shift formulas on the preimages are equivalent to a unique
semilinear operator giving a cyclic step and generating the entire chain.
The family need only satisfy the inclusion at the chosen origin, and
separation is only required at `k` and `k + a`. -/
theorem forall_mem_torusExpansion_iff_existsUnique_hasCyclicStep
    (g : Γ(M, U) →ₛₗ[τ₀] Γ(M, U))
    (hg : Function.Surjective (π.comp (semilinearTorusExpansion R q i g)))
    {u v : ℤ} (hb : (m : ℤ) * u + a * v = 1) (k : ℤ)
    (hhaus : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) (L k))
    (hhausa : IsHausdorff (Ideal.span {(PowerSeries.X : R⟦X⟧)}) (L (k + a)))
    (hk : L (k + 1) ≤ L k) :
    ((∀ n x, j x ∈ L n ↔ j (torusCoordinateAlgEquiv R i (T 1) • x) ∈ L (n + m)) ∧
      ∀ n x, j x ∈ L n ↔ j (g x) ∈ L (n + a)) ↔
      ∃! F : A ≃ₗ[R] A, (∀ c : R⸨X⸩, ∀ x, F (c • x) = TauCeti.LaurentSeries.rescale p c • F x) ∧
        Function.Semiconj j g F ∧ HasCyclicStep z F m a u v cut(k) ∧
        ∀ t : ℤ, (z ^ u * F ^ v) ^ t • cut(k) = cut(k + t) := by
  have recover (F : A ≃ₗ[R] A)
      (hs : ∀ c : R⸨X⸩, ∀ x, F (c • x) = TauCeti.LaurentSeries.rescale p c • F x)
      (hc : HasCyclicStep z F m a u v cut(k))
      (ht : ∀ t : ℤ, (z ^ u * F ^ v) ^ t • cut(k) = cut(k + t)) :=
    MonomialFiber.smul_eq_of_parameter_zpow (L := fun l ↦ cut(l)) (k := k)
      (LinearEquiv.smulOfUnit_commute p z) (LinearEquiv.smulOfUnit_commute p F)
      (mul_coordinate hs) (smulOfUnit_smul p _) hc.bezout hc.turn ht
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨F, ⟨hs, hc, hF⟩, hu⟩ :=
      existsUnique_semiconj_of_torusExpansion R q i hp L (fun n ↦ L (n + a)) hspan k hhaus hhausa
        g hg h
    have hz (n : ℤ) : z • cut(n) = cut(n + m) := by
      apply SetLike.coe_injective
      rw [coe_pointwise_smul, ← Set.image_smul]
      simp only [LinearEquiv.smul_def, coordinate_apply, Set.image_smul]
      simpa only [zpow_one, coe_restrictScalars] using
        unitX_zpow_smul_eq_of_torusExpansion R i hp (hspan n) (L (n + m)) 1 (hx n)
    refine ⟨F, ⟨hs, hc, hasCyclicStep_of_shift hz hF hb (restrictScalars_mono R hk), fun t ↦ by
      simpa using TauCeti.zpow_smul_eq_add_zsmul
        (MonomialFiber.parameter_smul_eq_add_one_of_shift hz hF hb) t k⟩, ?_⟩
    rintro G ⟨hs', hc', hG, ht⟩
    exact hu G ⟨hs', hc', (recover G hs' hG ht).2⟩
  · rintro ⟨F, ⟨hs, hc, hF, ht⟩, _⟩
    obtain ⟨hz, hf⟩ := recover F hs hF ht
    constructor
    · intro n x
      change j x ∈ cut(n) ↔
        π (torusExpansion R M i (torusCoordinateAlgEquiv R i (T 1) • x)) ∈ cut(n + m)
      rw [torusExpansion_T_smul, LinearMap.map_smul_of_tower, zpow_one,
        ← coordinate_apply, ← LinearEquiv.smul_def, ← hz]
      exact Set.smul_mem_smul_set_iff.symm
    · intro n x
      rw [hc x]
      change j x ∈ cut(n) ↔ F • j x ∈ cut(n + a)
      rw [← hf]
      exact Set.smul_mem_smul_set_iff.symm

end QPainleve.ToricQConnection
