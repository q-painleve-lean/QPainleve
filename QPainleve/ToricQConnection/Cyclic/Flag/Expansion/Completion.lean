/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Completion
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.AdicCompletion.Basic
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

local notation "P" => projectiveLine R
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

/-- A single completed cut recovers the product of the selected steps. -/
def jointCompletionEquiv (hp : Function.Surjective π) (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) :
    letI := torusPolynomialModuleAt R M i
    letI := Module.compHom ↥prod(k,j) (algebraMap R[X] R⟦X⟧)
    AdicCompletion I cut(k,j) ≃ₗ[R[X]] prod(k,j) := by
  have := complete_pi_lattice R D k j
  exact torusLatticeCompletionEquiv R i hp
    (span_pi_eq_top fun a ↦ ((D a).lattice (k a) (j a)).span_eq_top)

include hp

@[simp] theorem jointCompletionEquiv_of (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) (x : cut(k,j)) :
    letI := torusPolynomialModuleAt R M i
    (jointCompletionEquiv R i D hp k j (AdicCompletion.of _ _ x) : ∀ a, A a) =
      π (torusExpansion R M i x) := by
  have := complete_pi_lattice R D k j
  exact torusLatticeCompletionEquiv_of R i hp
    (span_pi_eq_top fun a ↦ ((D a).lattice (k a) (j a)).span_eq_top) x

variable {l k : ι → ℤ} {s j : ∀ a, Fin (r a + 1)}
    (h : ∀ a, (D a).lattice (l a) (s a) ≤ (D a).lattice (k a) (j a))

variable (π) in
omit hp [Finite ι] in
/-- Simultaneous refinement of the cuts gives an inclusion on sections. -/
theorem torusLatticePreimage_le
    (h : ∀ a, (D a).lattice (l a) (s a) ≤ (D a).lattice (k a) (j a)) :
    letI := torusPolynomialModuleAt R M i
    cut(l,s) ≤ cut(k,j) := by
  let := torusPolynomialModuleAt R M i
  apply torusLatticePreimage_mono
  exact pi_mono fun a _ ↦ h a

include h

/-- The completed inclusion is injective, and a point of the ambient
completion lies in its image exactly when every finer bound holds. -/
theorem bijOn_map_inclusion_jointPreimage :
    letI := torusPolynomialModuleAt R M i
    Set.BijOn (AdicCompletion.map I (inclusion (torusLatticePreimage_le R i D π h)))
      Set.univ {x | ∀ a, (jointCompletionEquiv R i D hp k j x : ∀ a, A a) a ∈
        (D a).lattice (l a) (s a)} := by
  let := torusPolynomialModuleAt R M i
  have := complete_pi_lattice R D k j
  have := complete_pi_lattice R D l s
  have hh : prod(l,s) ≤ prod(k,j) := pi_mono fun a _ ↦ h a
  simpa only [Submodule.mem_pi, Set.mem_univ, forall_const, ProjectiveLattice.mem_toSubmodule,
    jointCompletionEquiv] using
    bijOn_map_inclusion_torusLatticePreimage R i hp
      (span_pi_eq_top fun a ↦ ((D a).lattice (l a) (s a)).span_eq_top)
      (span_pi_eq_top fun a ↦ ((D a).lattice (k a) (j a)).span_eq_top) hh

omit h

/-- Advancing each degree by its own period corresponds to the same
parameter ideal on the completed cut, also at infinity. -/
theorem bijOn_map_inclusion_add_period (k : ι → ℤ) (j : ∀ a, Fin (r a + 1)) :
    letI := torusPolynomialModuleAt R M i
    Set.BijOn (AdicCompletion.map I (inclusion
      (torusLatticePreimage_le R i D π (l := fun a ↦ k a + m a) (k := k) (s := j) (j := j)
        (fun a ↦ (D a).lattice_left_antitone (j a) (by simp)))))
      Set.univ (↑((Polynomial.X : R[X]) •
        (⊤ : Submodule R[X] (AdicCompletion I cut(k,j)))) : Set _) := by
  let := torusPolynomialModuleAt R M i
  let e := jointCompletionEquiv R i D hp k j
  have he (x : AdicCompletion I cut(k,j)) (a : ι) :
      (e ((Polynomial.X : R[X]) • x) : ∀ a, A a) a =
        (PowerSeries.X : R⟦X⟧) • (e x : ∀ a, A a) a := by
    let := Module.compHom ↥prod(k,j) (algebraMap R[X] R⟦X⟧)
    rw [_root_.map_smul]
    change (algebraMap R[X] R⟦X⟧ Polynomial.X) • (e x : ∀ a, A a) a = _
    rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X]
  have hb := bijOn_map_inclusion_jointPreimage R i D hp
    (l := fun a ↦ k a + m a) (k := k) (s := j) (j := j)
    (fun a ↦ (D a).lattice_left_antitone (j a) (by simp))
  convert hb using 1
  ext x
  change x ∈ (Polynomial.X : R[X]) • (⊤ : Submodule R[X] (AdicCompletion I cut(k,j))) ↔
    ∀ a, (e x : ∀ a, A a) a ∈ ((D a).lattice (k a + m a) (j a)).toSubmodule
  simp only [lattice_add_period, mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, _, rfl⟩ a
    exact ⟨_, mem_pi.mp (e y).property a (Set.mem_univ _), (he y a).symm⟩
  · intro hx
    choose z hz hz' using hx
    obtain ⟨y, hy⟩ := e.surjective ⟨z, mem_pi.mpr fun a _ ↦ hz a⟩
    refine ⟨y, mem_top, e.injective (Subtype.ext (funext fun a ↦ ?_))⟩
    rw [he, hy]
    exact hz' a

end QPainleve.ToricQConnection.CyclicEndFlag
