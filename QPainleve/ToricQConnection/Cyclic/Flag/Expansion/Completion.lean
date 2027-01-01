/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Completion
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
import Mathlib.Algebra.Module.PointwisePi
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Recovering the periodic flags inside one completed cut

Choose a cut separately in every ordered flag at one end. Inside
the completion of the corresponding space of torus sections, the
completed inclusions recover all finer steps simultaneously.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Polynomial Pointwise
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti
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

local notation "I" => Ideal.span {(Polynomial.X : R[X])}
local notation "lat(" k "," j ")" => fun a ↦ ProjectiveLattice.toSubmodule
  (lattice (D a) (k a) (j a))
local notation "prod(" k "," j ")" => Submodule.pi Set.univ (lat(k,j))
local notation "cut(" k "," j ")" => torusLatticePreimage R i π prod(k,j)

/-- The polynomial cut has the same underlying sections as the
coefficient-module filtration defined by the joint expansion. -/
theorem coe_torusLatticePreimage_eq_jointPreimage (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) :
    letI := laurentModuleAt R M i
    letI := sectionsBaseModule R M U
    letI := isScalarTower_laurentModule R M i
    letI := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ (∀ a, A a)
    (cut(k,j) : Set Γ(M, U)) = jointPreimage D
      ((π.restrictScalars R).comp ((torusExpansion R M i).restrictScalars R)) k j := by
  let := laurentModuleAt R M i
  let := sectionsBaseModule R M U
  have := isScalarTower_laurentModule R M i
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ (∀ a, A a)
  ext x
  simp [Submodule.mem_pi]

variable {π} [Finite ι] (hp : Function.Surjective π)

private theorem complete_pi_lattice (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) :
    IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) prod(k,j) := by
  have (a : ι) := IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
    ((D a).lattice (k a) (j a)).toSubmodule
  exact IsAdicComplete.of_linearEquiv (Submodule.piEquiv (lat(k,j))).symm

include hp in
private theorem span_pi_lattice (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) :
    span R⸨X⸩ (prod(k,j) : Set (∀ a, A a)) = LinearMap.range π :=
  (span_pi_eq_top fun a ↦ ((D a).lattice (k a) (j a)).span_eq_top).trans
    (LinearMap.range_eq_top.mpr hp).symm

/-- A single completed cut recovers the product of the selected steps. -/
def jointCompletionEquiv (hp : Function.Surjective π) (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) :
    letI := torusPolynomialModuleAt R M i
    letI := Module.compHom ↥prod(k,j) (algebraMap R[X] R⟦X⟧)
    AdicCompletion I cut(k,j) ≃ₗ[R[X]] prod(k,j) := by
  have := complete_pi_lattice R D k j
  exact torusLatticeCompletionEquiv R i (span_pi_lattice R i D hp k j)

include hp

/-- The comparison on a completed cyclic cut agrees on every point with
the comparison for the product bound, so its naturality applies to maps of cuts. -/
theorem jointCompletionEquiv_eq_torusLatticeCompletionEquiv
    (k : ι → ℤ) (j : ∀ a, Fin (r a + 1))
    [IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) prod(k,j)]
    (hL : span R⸨X⸩ (prod(k,j) : Set (∀ a, A a)) = LinearMap.range π) :
    letI := torusPolynomialModuleAt R M i
    letI := Module.compHom ↥prod(k,j) (algebraMap R[X] R⟦X⟧)
    jointCompletionEquiv R i D hp k j = torusLatticeCompletionEquiv R i hL := by rfl

@[simp] theorem jointCompletionEquiv_of (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) (x : cut(k,j)) :
    letI := torusPolynomialModuleAt R M i
    (jointCompletionEquiv R i D hp k j (AdicCompletion.of _ _ x) : ∀ a, A a) =
      π (torusExpansion R M i x) := by
  have := complete_pi_lattice R D k j
  exact torusLatticeCompletionEquiv_of R i (span_pi_lattice R i D hp k j) x

@[simp] theorem of_jointCompletionEquiv (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) :
    letI := torusPolynomialModuleAt R M i
    letI := Module.compHom ↥prod(k,j) (algebraMap R[X] R⟦X⟧)
    ∀ x, AdicCompletion.of I prod(k,j) (jointCompletionEquiv R i D hp k j x) =
      AdicCompletion.map I (torusLatticeMap R i π prod(k,j)) x := by
  have := complete_pi_lattice R D k j
  exact of_torusLatticeCompletionEquiv R i (span_pi_lattice R i D hp k j)

section

variable {p' : ι → Rˣ} {F' : ∀ a, A a ≃ₗ[R] A a} {m' r' : ι → ℕ} {b' : ι → ℤ}
    {t' : ∀ a, Fin (r' a) → R} {d' : ∀ a, Fin (r' a) → ℕ}
    {L' : ∀ a, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A a)}
    (E : ∀ a, CyclicEndFlag (p' a) (F' a) (m' a) (b' a) (t' a) (d' a) (L' a))
    {l k : ι → ℤ} {s : ∀ a, Fin (r' a + 1)} {j : ∀ a, Fin (r a + 1)}
    (h : ∀ a, (E a).lattice (l a) (s a) ≤ (D a).lattice (k a) (j a))

variable (π) in
omit hp [Finite ι] in
/-- Simultaneous refinement of the cuts gives an inclusion on sections. -/
theorem torusLatticePreimage_le
    (h : ∀ a, (E a).lattice (l a) (s a) ≤ (D a).lattice (k a) (j a)) :
    letI := torusPolynomialModuleAt R M i
    torusLatticePreimage R i π (Submodule.pi Set.univ fun a ↦
      ((E a).lattice (l a) (s a)).toSubmodule) ≤ cut(k,j) := by
  let := torusPolynomialModuleAt R M i
  apply torusLatticePreimage_mono
  exact pi_mono fun a _ ↦ h a

include h

/-- The completed inclusion is injective, and a point of the ambient
completion lies in its image exactly when every finer bound holds. -/
theorem bijOn_adicCompletion_map_inclusion_torusLatticePreimage :
    letI := torusPolynomialModuleAt R M i
    Set.BijOn (AdicCompletion.map I (inclusion (torusLatticePreimage_le R i D π E h)))
      Set.univ {x | ∀ a, (jointCompletionEquiv R i D hp k j x : ∀ a, A a) a ∈
        (E a).lattice (l a) (s a)} := by
  let := torusPolynomialModuleAt R M i
  have := complete_pi_lattice R D k j
  have := complete_pi_lattice R E l s
  have hh : Submodule.pi Set.univ (fun a ↦ ((E a).lattice (l a) (s a)).toSubmodule) ≤ prod(k,j) :=
    pi_mono fun a _ ↦ h a
  simpa only [Submodule.mem_pi, Set.mem_univ, forall_const, ProjectiveLattice.mem_toSubmodule,
    jointCompletionEquiv] using
    TauCeti.AlgebraicGeometry.projectiveLine.bijOn_adicCompletion_map_inclusion_torusLatticePreimage
      R i (span_pi_lattice R i E hp l s) (span_pi_lattice R i D hp k j) hh

end

/-- Advancing each degree by its own period corresponds to the same
parameter ideal on the completed cut, also at infinity. -/
theorem bijOn_adicCompletion_map_inclusion_add_period (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) :
    letI := torusPolynomialModuleAt R M i
    Set.BijOn (AdicCompletion.map I (inclusion
      (torusLatticePreimage_le R i D π D (l := fun a ↦ k a + m a) (k := k) (s := j) (j := j)
        (fun a ↦ (D a).lattice_left_antitone (j a) (by simp)))))
      Set.univ (↑((Polynomial.X : R[X]) •
        (⊤ : Submodule R[X] (AdicCompletion I cut(k,j)))) : Set _) := by
  let := torusPolynomialModuleAt R M i
  let e := jointCompletionEquiv R i D hp k j
  have hb := bijOn_adicCompletion_map_inclusion_torusLatticePreimage R i D hp D
    (l := fun a ↦ k a + m a) (k := k) (s := j) (j := j)
    (fun a ↦ (D a).lattice_left_antitone (j a) (by simp))
  convert hb using 1
  ext x
  change x ∈ (Polynomial.X : R[X]) • (⊤ : Submodule R[X] (AdicCompletion I cut(k,j))) ↔
    ∀ a, (e x : ∀ a, A a) a ∈ ((D a).lattice (k a + m a) (j a)).toSubmodule
  let := Module.compHom (∀ a, A a) (algebraMap R[X] R⟦X⟧)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ (∀ a, A a)
  let g := ((prod(k,j)).restrictScalars R[X]).subtype.comp e.toLinearMap
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  rw [← Submodule.comap_map_eq_of_injective hg ((Polynomial.X : R[X]) •
    (⊤ : Submodule R[X] (AdicCompletion I cut(k,j)))), mem_comap,
    Submodule.map_pointwise_smul, Submodule.map_top]
  rw [show LinearMap.range g = (prod(k,j)).restrictScalars R[X] by
    unfold g
    erw [LinearEquiv.range_comp, Submodule.range_subtype]]
  rw [← SetLike.mem_coe, Submodule.coe_pointwise_smul]
  change g x ∈ (algebraMap R[X] R⟦X⟧ Polynomial.X) •
    Set.pi Set.univ (fun a ↦ (lat(k,j) a : Set (A a))) ↔ _
  rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X, smul_univ_pi]
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Pi.smul_apply, lattice_add_period,
    ← Submodule.coe_pointwise_smul, SetLike.mem_coe]
  rfl

end QPainleve.ToricQConnection.CyclicEndFlag
