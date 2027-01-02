/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Polynomial
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Rows
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology.FinitePresentation

/-!
# The obstruction to simultaneous lifting at cyclic cuts

Separate approximation at each end identifies the obstruction with
first cohomology. On representatives the sign is fixed by subtracting
the lift at zero from the lift at infinity.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory MonoidalCategory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open LinearMap TauCeti TauCeti.AlgebraicGeometry.Scheme.Modules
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
local notation "P" => cutRow R D π s

variable (k : (Σ i, ι i) → ℤ)
    [∀ i, Finite (ι i)] [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]

local notation "C(" l ")" => cutPolynomialLattices R D π (fun i j ↦ l (Sigma.mk i j)) s
local notation "E(" l ")" =>
  ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle C(l))

private theorem not_zero_iff_one {i : Fin 2} : (¬ i = 0) ↔ i = 1 := by omega

local notation "pos" => fun b : I ↦ Sigma.fst b = 0
local notation "Aₖ" => fun b ↦ P b (k b)
local notation "neg" => fun b : I ↦ ¬Sigma.fst b = 0
local notation "su" => surjective_pi_mkQ_cutRow_subtype R D π s k pos 0 (fun _ ↦ id)
local notation "sv" => surjective_pi_mkQ_cutRow_subtype R D π s k neg 1
  (fun _ ↦ not_zero_iff_one.mp)

private theorem mem_zero_chart (x : Γ(M, U(R))) :
    (∀ b : I, b.1 = 0 → x ∈ P b (k b)) ↔ x ∈ (C(k)).chart 0 := by
  simp [Sigma.forall]

private theorem mem_infty_chart (x : Γ(M, U(R))) :
    (∀ b : I, ¬b.1 = 0 → x ∈ P b (k b)) ↔ x ∈ (C(k)).chart 1 := by
  simp [Sigma.forall, Fin.forall_fin_two]

local notation "h₀" => mem_zero_chart R D π s k
local notation "h₁" => mem_infty_chart R D π s k

/-- Global sections in the original torus coordinates. -/
def cohomologyZeroEquivCutIntersection :
    Cohomology E(k) 0 ≃ₗ[R] intersectionStep P k :=
  ((C(k)).cohomologyZeroEquivKer Aₖ pos h₀ h₁).trans
    (LinearEquiv.ofEq _ _ (by rw [← filtrationDiagonal_def P, ker_filtrationDiagonal]))

@[simp] theorem cohomologyZeroEquivCutIntersection_apply (x : Cohomology E(k) 0) :
    (cohomologyZeroEquivCutIntersection R D π s k x).val =
      (C(k)).gluedLaurentEquiv ((E(k)).presheaf.map (U(R)).leTop.op (cohomologyZeroEquiv E(k) x)) :=
  (C(k)).cohomologyZeroEquivKer_apply Aₖ pos h₀ h₁ x

@[simp] theorem cohomologyZeroEquivCutIntersection_symm_apply (w : intersectionStep P k) :
    (E(k)).presheaf.map (U(R)).leTop.op (cohomologyZeroEquiv E(k)
      ((cohomologyZeroEquivCutIntersection R D π s k).symm w)) =
        (C(k)).gluedLaurentEquiv.symm w.val := by
  rw [LinearEquiv.eq_symm_apply, ← cohomologyZeroEquivCutIntersection_apply R D π s k,
    LinearEquiv.apply_symm_apply]

local notation "δ" => mayerVietorisBoundaryLinear E(k) D(R,0) D(R,1) (basicOpen_coord_sup_eq_top R)

/-- The cokernel of the actual diagonal on torus sections, including
all intermediate positions and arbitrary signed degrees. -/
def cutCokernelEquivCohomologyOne :
    ((∀ b, Γ(M, U(R)) ⧸ P b (k b)) ⧸ range (filtrationDiagonal P k)) ≃ₗ[R] Cohomology E(k) 1 :=
  (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (filtrationDiagonal_def P k))) ≪≫ₗ
    (C(k)).cokernelEquivCohomologyOne Aₖ pos h₀ h₁ su sv

theorem cutCokernelEquivCohomologyOne_mk (w z : Γ(M, U(R))) (y : (∀ b, Γ(M, U(R)) ⧸ P b (k b)))
    (hw : ∀ b : I, b.1 = 0 → (P b (k b)).mkQ w = y b)
    (hz : ∀ b : I, b.1 = 1 → (P b (k b)).mkQ z = y b) :
    cutCokernelEquivCohomologyOne R D π s k (Submodule.Quotient.mk y) =
      δ ((C(k)).gluedLaurentEquiv.symm (z - w)) := by
  rw [cutCokernelEquivCohomologyOne, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact (C(k)).cokernelEquivCohomologyOne_mk Aₖ pos h₀ h₁ su sv w z y hw
    (fun b hb ↦ hz b (not_zero_iff_one.mp hb))

/-- A boundary is represented by the principal parts of the section
at infinity and zero principal parts at zero. -/
@[simp] theorem cutCokernelEquivCohomologyOne_symm_boundary (x : Γ(E(k), U(R))) :
    (cutCokernelEquivCohomologyOne R D π s k).symm (δ x) =
      Submodule.Quotient.mk (fun b ↦
        if b.1 = 0 then 0 else (P b (k b)).mkQ ((C(k)).gluedLaurentEquiv x)) := by
  rw [cutCokernelEquivCohomologyOne, LinearEquiv.symm_trans_apply,
    PolynomialLattices.cokernelEquivCohomologyOne_symm_boundary, toCokernelPi_apply,
    LinearEquiv.symm_apply_eq, Submodule.quotEquivOfEq_mk]

/-- The diagonal admits simultaneous lifts exactly at the acyclic cuts. -/
theorem surjective_filtrationDiagonal_cutRow_iff :
    Function.Surjective (filtrationDiagonal P k) ↔ Subsingleton (Cohomology E(k) 1) := by
  rw [filtrationDiagonal_def]
  exact (C(k)).surjective_iff_subsingleton_cohomologyOne Aₖ pos h₀ h₁ su sv

/-- At every surjective cut the common intersection is a vector bundle,
even when the dimensions at different points of the base vary. -/
theorem finite_projective_cutIntersection
    (h : Function.Surjective (filtrationDiagonal P k)) :
    Module.Finite R (intersectionStep P k) ∧ Module.Projective R (intersectionStep P k) := by
  obtain ⟨hf, hp, _⟩ :=
    finite_projective_cohomology_zero_and_baseChange_of_subsingleton_cohomology_one R
      (C(k)).bundle ((surjective_filtrationDiagonal_cutRow_iff R D π s k).mp h)
  let e := cohomologyZeroEquivCutIntersection R D π s k
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

end QPainleve.ToricQConnection.CyclicEndFlag
