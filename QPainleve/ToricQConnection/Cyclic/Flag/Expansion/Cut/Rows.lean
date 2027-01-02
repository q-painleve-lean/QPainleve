/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Splitting
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.DiagonalGluing.Basic
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Algebraization
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Approximation
import QPainleve.RingTheory.LaurentSeries.ScalarTower
import TauCeti.Logic.Equiv.Basic
import TauCeti.Logic.Function.Extend

/-!
# Rows on the common torus of two split formal charts

The rows are indexed by the disjoint union of the two sets of factors.
Their degrees use the local parameter at each end. Suppose the factor
lattices recover the two formal charts of a bundle `V`. At the last
flag positions, degree zero at both ends recovers `V`. Increasing only
the degrees at infinity by one full period on each factor gives the
reference cut for `V(−∞)`.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory MonoidalCategory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

open scoped TorusAtZero

variable {M : (projectiveLine R).Modules}
    {ι : Fin 2 → Type*} {A : ∀ i, ι i → Type*}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    [∀ i j, Module R⟦X⟧ (A i j)] [∀ i j, Module R⸨X⸩ (A i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (A i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (A i j)]
    {L : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {p : ∀ i, ι i → Rˣ} {F : ∀ i j, A i j ≃ₗ[R] A i j}
    {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {t : ∀ i j, Fin (r i j) → R} {d : ∀ i j, Fin (r i j) → ℕ}
    (D : ∀ i j, CyclicEndFlag (p i j) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (π : ∀ i, torusExpansionModule R M i ≃ₗ[R⸨X⸩] ∀ j, A i j)
    (s : ∀ i j, Fin (r i j + 1))

local notation "I" => Sigma ι

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

local notation "f(" i ")" => torusExpansionComponents R i (LinearEquiv.toLinearMap (π i))

/-- The row of Laurent sections cut out by one factor of a split
punctured expansion, at any fixed position of its cyclic flag. -/
def cutRow (b : Σ i, ι i) (n : ℤ) : Submodule R Γ(M, U(R)) :=
  (D b.1 b.2).expansionStep ((LinearMap.proj b.2).comp f(b.1)) n (s b.1 b.2)

local notation "P" => cutRow R D π s

/-- Increasing the flag position relaxes the bound at that component. -/
theorem cutRow_mono_position {v : ∀ i j, Fin (r i j + 1)} (b : I) (n : ℤ)
    (h : s b.1 b.2 ≤ v b.1 b.2) : P b n ≤ cutRow R D π v b n :=
  (D b.1 b.2).expansionStep_monotone _ n h

@[simp] theorem mem_cutRow (b : I) (n : ℤ) (x : Γ(M, U(R))) :
    x ∈ P b n ↔ π b.1 (torusExpansion R M b.1 x) b.2 ∈
      (D b.1 b.2).lattice n (s b.1 b.2) := by
  simp only [cutRow, mem_expansionStep, LinearMap.comp_apply, LinearMap.proj_apply,
    torusExpansionComponents_apply, LinearEquiv.coe_toLinearMap]

theorem cutRow_eq_expansionStep (b : I) (n : ℤ) :
    P b n = (D b.1 b.2).expansionStep
      (torusExpansionComponents R b.1 ((LinearMap.proj b.2).comp (π b.1).toLinearMap))
      n (s b.1 b.2) := by
  ext x
  simp

theorem cutRow_antitone (b : I) : Antitone (P b) :=
  (D b.1 b.2).expansionStep_antitone _ _

@[simp] theorem iSup_cutRow (b : I) : ⨆ n, P b n = ⊤ :=
  (D b.1 b.2).iSup_expansionStep _ _

@[simp] theorem iInf_cutRow (b : I) :
    ⨅ n, P b n = LinearMap.ker ((LinearMap.proj b.2).comp f(b.1)) :=
  (D b.1 b.2).iInf_expansionStep _ _

variable (k : (Σ i, ι i) → ℤ)

/-- Each block of the diagonal admits simultaneous lifts, independently
of the other end, even when individual projections have kernels. -/
theorem surjective_pi_mkQ_cutRow (i : Fin 2) [Finite (ι i)] :
    Function.Surjective (LinearMap.pi fun j : ι i ↦ (P ⟨i, j⟩ (k ⟨i, j⟩)).mkQ) := by
  refine surjective_pi_mkQ_expansionStep (D i)
    (f := fun j ↦ (LinearMap.proj j).comp f(i)) ?_ ?_ (fun j ↦ k ⟨i, j⟩) (s i)
  · exact unitX_smul_range_torusExpansionComponents R i (π i).toLinearMap
  · have h : span R⸨X⸩ (Set.range f(i)) = ⊤ :=
      (span_range_torusExpansionComponents R i _).trans
        (LinearMap.range_eq_top.mpr (π i).surjective)
    simp only [LinearMap.pi_proj_comp, h, Submodule.map_top, LinearMap.range_eq_top.mpr
      (LinearMap.proj_surjective _), Submodule.pi_top]

/-- Restricting the two-ended diagonal to any subset of one block is
surjective. -/
theorem surjective_pi_mkQ_cutRow_subtype (e : I → Prop) (i : Fin 2) [Finite (ι i)]
    (he : ∀ b, e b → b.1 = i) :
    Function.Surjective (LinearMap.pi fun b : Subtype e ↦ (P b.val (k b.val)).mkQ) := by
  let g : Subtype e → ι i := Equiv.sigmaSubtype i ∘ Subtype.map id he
  have hg : Function.Injective g :=
    (Equiv.sigmaSubtype i).injective.comp (Subtype.map_injective _ Function.injective_id)
  have hb (b : Subtype e) : (⟨i, g b⟩ : I) = b.val :=
    Equiv.sigma_mk_sigmaSubtype i ⟨b.val, he b.val b.property⟩
  let eqv := Equiv.piCongrRight fun b : Subtype e ↦
    (Submodule.quotEquivOfEq (P ⟨i, g b⟩ (k ⟨i, g b⟩)) (P b.val (k b.val)) (by rw [hb b])).toEquiv
  have hcomp := (eqv.surjective.comp (hg.surjective_pi_comp_right
    (G := fun j ↦ Γ(M, U(R)) ⧸ P ⟨i, j⟩ (k ⟨i, j⟩)) 0)).comp
    (surjective_pi_mkQ_cutRow R D π s k i)
  convert hcomp using 1
  ext x b
  simp [eqv]

variable [∀ i, Finite (ι i)] [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]

/-- The entire family of algebraizations is diagonal for any weight
whose sign distinguishes the two ends. -/
theorem isDiagonal_cutPolynomialLattices (b : I → ℤ)
    (hb : ∀ a, b a ≠ 0) (h : ∀ a, 0 < b a ↔ a.1 = 0) :
    PolynomialLattices.IsDiagonal
      (fun c : I → ℤ ↦ cutPolynomialLattices R D π (fun i j ↦ c ⟨i, j⟩) s) P b := by
  have hn (a) : b a < 0 ↔ a.1 = 1 := by
    have := hb a
    have := h a
    omega
  intro c i
  ext x
  fin_cases i <;> simp [mem_cutPolynomialLattices_chart, h, hn, Sigma.forall]

end QPainleve.ToricQConnection.CyclicEndFlag
