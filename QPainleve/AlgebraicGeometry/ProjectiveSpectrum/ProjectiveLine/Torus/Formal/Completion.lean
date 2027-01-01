/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Completion
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Recovering a formal factor from a bound on torus sections

In either chart, impose a lattice condition after a linear
projection from the punctured module. Completing just those sections
recovers the lattice when its span equals the image. Neither regularity on
the chart nor injectivity of the projected expansion is needed.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Polynomial
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules) (i : Fin 2)

variable {M} {A : Type*} [AddCommGroup A] [Module R⟦X⟧ A] [Module R⸨X⸩ A]
    [IsScalarTower R⟦X⟧ R⸨X⸩ A]
    (π : torusExpansionModule R M i →ₗ[R⸨X⸩] A) (L : Submodule R⟦X⟧ A)

local notation "act(" V ")" => Module.compHom V (algebraMap R[X] R⟦X⟧)
local notation "laur(" V ")" => Module.compHom V (algebraMap R[T;T⁻¹] R⸨X⸩)
local notation "I" => Ideal.span {(Polynomial.X : R[X])}

local notation "j" => LinearMap.comp (LinearMap.restrictScalars R[T;T⁻¹] π)
  (torusExpansion R M i)

local macro "torusExpansionInstances" R:ident M:ident i:ident A:ident : tactic =>
  `(tactic| (
    let := laurentModuleAt $R $M $i
    let := torusPolynomialModuleAt $R $M $i
    let := Module.compHom $A (algebraMap $R[T;T⁻¹] $R⸨X⸩)
    let := Module.compHom $A (algebraMap $R[X] $R⟦X⟧)
    have := IsScalarTower.of_compHom $R[T;T⁻¹] $R⸨X⸩ $A
    have := isScalarTower_torusPolynomialModuleAt $R $M $i
    have := IsScalarTower.of_compHom $R[X] $R⟦X⟧ $A
    have := QPainleve.laurentPolynomial_isScalarTower_of_laurentSeries $R $A))

/-- The projected expansion, linear over the chart polynomial ring. -/
def projectedTorusExpansion (π : torusExpansionModule R M i →ₗ[R⸨X⸩] A) :
    letI := torusPolynomialModuleAt R M i
    letI := act(A)
    Γ(M, U) →ₗ[R[X]] A := by
  torusExpansionInstances R M i A
  exact ((π.restrictScalars R[T;T⁻¹]).comp (torusExpansion R M i)).restrictScalars R[X]

@[simp] theorem projectedTorusExpansion_apply (x : Γ(M, U)) :
    projectedTorusExpansion R i π x = π (torusExpansion R M i x) := by rfl

/-- The polynomial submodule cut out by a single projected lattice bound. -/
def torusLatticePreimage (π : torusExpansionModule R M i →ₗ[R⸨X⸩] A)
    (L : Submodule R⟦X⟧ A) :
    letI := torusPolynomialModuleAt R M i
    Submodule R[X] Γ(M, U) := by
  let := torusPolynomialModuleAt R M i
  let := act(A)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ A
  exact (L.restrictScalars R[X]).comap (projectedTorusExpansion R i π)

theorem torusLatticePreimage_def :
    letI := torusPolynomialModuleAt R M i
    letI := act(A)
    letI := IsScalarTower.of_compHom R[X] R⟦X⟧ A
    torusLatticePreimage R i π L =
      (L.restrictScalars R[X]).comap (projectedTorusExpansion R i π) := by rfl

/-- The projected expansion restricted to sections satisfying the bound. -/
def torusLatticeMap :
    letI := torusPolynomialModuleAt R M i
    letI := act(↥L)
    torusLatticePreimage R i π L →ₗ[R[X]] L := by
  let := torusPolynomialModuleAt R M i
  let := act(A)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ A
  exact (projectedTorusExpansion R i π).submoduleComap (L.restrictScalars R[X])

/-- As a bundled map, the restricted expansion is the map on the comap of the
bound, after identifying the two descriptions of its domain. -/
theorem torusLatticeMap_def :
    letI := torusPolynomialModuleAt R M i
    letI := act(A)
    letI := IsScalarTower.of_compHom R[X] R⟦X⟧ A
    torusLatticeMap R i π L =
      ((projectedTorusExpansion R i π).submoduleComap (L.restrictScalars R[X])).comp
        (LinearEquiv.ofEq _ _ (torusLatticePreimage_def R i π L)).toLinearMap := by rfl

@[simp] theorem torusLatticeMap_apply (x : torusLatticePreimage R i π L) :
    (torusLatticeMap R i π L x : A) = π (torusExpansion R M i x) := by rfl

@[simp] theorem mem_torusLatticePreimage {x : Γ(M, U)} :
    x ∈ torusLatticePreimage R i π L ↔ π (torusExpansion R M i x) ∈ L := Iff.rfl

variable {π L}

/-- Weakening a lattice bound enlarges its polynomial preimage. -/
theorem torusLatticePreimage_mono (π : torusExpansionModule R M i →ₗ[R⸨X⸩] A)
    {K : Submodule R⟦X⟧ A} (h : L ≤ K) :
    letI := torusPolynomialModuleAt R M i
    torusLatticePreimage R i π L ≤ torusLatticePreimage R i π K := by
  let := torusPolynomialModuleAt R M i
  exact fun _ hx ↦ h hx

variable (hL : span R⸨X⸩ (L : Set A) = LinearMap.range π)

include hL

omit [IsScalarTower R⟦X⟧ R⸨X⸩ A] in
/-- The projected Laurent sections span precisely the span of the given bound. -/
theorem span_eq_span_projected :
    letI := laurentModuleAt R M i
    letI := laur(A)
    letI := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ A
    span R⸨X⸩ (L : Set A) = span R⸨X⸩ (Set.range j) := by
  let := laurentModuleAt R M i
  let := laur(A)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ A
  have h := Submodule.span_range_eq_span_range_comp_of_span_eq_top (S := R⸨X⸩)
    (isBaseChange_torusExpansion R M i).span_range_eq_top π
  rw [← LinearMap.coe_range, Submodule.span_eq] at h
  exact hL.trans h

/-- The projected expansion identifies every finite jet, including order zero. -/
theorem bijective_quotSMulTop_map_torusLatticeMap (n : ℕ) :
    letI := torusPolynomialModuleAt R M i
    letI := act(↥L)
    Function.Bijective (QuotSMulTop.map ((Polynomial.X : R[X]) ^ n)
      (torusLatticeMap R i π L)) := by
  torusExpansionInstances R M i A
  exact LinearMap.bijective_quotSMulTop_map_laurentPreimage (j)
    (span_eq_span_projected R i hL) n

/-- The comparison of completions does not require the lattice itself to be complete. -/
theorem bijective_adicCompletion_map_torusLatticeMap :
    letI := torusPolynomialModuleAt R M i
    letI := act(↥L)
    Function.Bijective (AdicCompletion.map I (torusLatticeMap R i π L)) := by
  torusExpansionInstances R M i A
  exact LinearMap.bijective_adicCompletion_map_laurentPreimage (j)
    (span_eq_span_projected R i hL)

variable [IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L]

/-- At either end, completing the polynomial preimage recovers the complete
lattice in the projected factor. -/
def torusLatticeCompletionEquiv
    (hL : span R⸨X⸩ (L : Set A) = LinearMap.range π) :
    letI := torusPolynomialModuleAt R M i
    letI := act(↥L)
    AdicCompletion I (torusLatticePreimage R i π L) ≃ₗ[R[X]] L := by
  torusExpansionInstances R M i A
  exact LinearMap.laurentCompletionEquiv (j) (span_eq_span_projected R i hL)

@[simp] theorem torusLatticeCompletionEquiv_of (x : torusLatticePreimage R i π L) :
    letI := torusPolynomialModuleAt R M i
    (torusLatticeCompletionEquiv R i hL (AdicCompletion.of _ _ x) : A) =
      π (torusExpansion R M i x) := by
  torusExpansionInstances R M i A
  exact LinearMap.laurentCompletionEquiv_of (j) (span_eq_span_projected R i hL) x

@[simp] theorem of_torusLatticeCompletionEquiv :
    letI := torusPolynomialModuleAt R M i
    letI := act(↥L)
    ∀ x, AdicCompletion.of I L (torusLatticeCompletionEquiv R i hL x) =
      AdicCompletion.map I (torusLatticeMap R i π L) x := by
  torusExpansionInstances R M i A
  exact LinearMap.of_laurentCompletionEquiv (j) (span_eq_span_projected R i hL)

/-- The comparison respects maps between the constrained section
modules and the formal factors. Agreement on sections suffices. -/
theorem torusLatticeCompletionEquiv_map {N : (projectiveLine R).Modules} {B : Type*}
    [AddCommGroup B] [Module R⟦X⟧ B] [Module R⸨X⸩ B] [IsScalarTower R⟦X⟧ R⸨X⸩ B]
    {ρ : torusExpansionModule R N i →ₗ[R⸨X⸩] B} {K : Submodule R⟦X⟧ B}
    [IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K]
    (hK : span R⸨X⸩ (K : Set B) = LinearMap.range ρ) :
    letI := torusPolynomialModuleAt R M i
    letI := torusPolynomialModuleAt R N i
    letI := act(↥L)
    letI := act(↥K)
    ∀ (b : L →ₗ[R[X]] K)
      (u : torusLatticePreimage R i π L →ₗ[R[X]] torusLatticePreimage R i ρ K),
      (∀ y, torusLatticeMap R i ρ K (u y) = b (torusLatticeMap R i π L y)) →
      ∀ x, torusLatticeCompletionEquiv R i hK (AdicCompletion.map I u x) =
        b (torusLatticeCompletionEquiv R i hL x) := by
  torusExpansionInstances R M i A
  torusExpansionInstances R N i B
  intro b u he x
  exact LinearMap.laurentCompletionEquiv_map (j)
    (span_eq_span_projected R i hL) (span_eq_span_projected R i hK) u b
    (fun y ↦ congrArg Subtype.val (he y)) x

/-- Completion preserves the inclusion of two bounds. Its image is
exactly the smaller lattice inside the recovered larger one. -/
theorem bijOn_adicCompletion_map_inclusion_torusLatticePreimage
    {K : Submodule R⟦X⟧ A} [IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K]
    (hK : span R⸨X⸩ (K : Set A) = LinearMap.range π) (h : L ≤ K) :
    letI := torusPolynomialModuleAt R M i
    Set.BijOn (AdicCompletion.map I (inclusion (torusLatticePreimage_mono R i π h)))
      Set.univ {x | (torusLatticeCompletionEquiv R i hK x : A) ∈ L} := by
  let := torusPolynomialModuleAt R M i
  let f := AdicCompletion.map I (inclusion (torusLatticePreimage_mono R i π h))
  let e := torusLatticeCompletionEquiv R i hL
  let d := torusLatticeCompletionEquiv R i hK
  let := act(↥L)
  let := act(↥K)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ ↥L
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ ↥K
  have he (x) : d (f x) = inclusion h (e x) :=
    torusLatticeCompletionEquiv_map R i hL hK ((inclusion h).restrictScalars R[X])
      (inclusion (torusLatticePreimage_mono R i π h)) (fun _ ↦ rfl) x
  have hb := (d.symm.injective.bijOn_image).comp
    (((inclusion_injective h).bijOn_image).comp e.bijective.bijOn_univ)
  rw [Set.image_univ, ← LinearMap.coe_range, Submodule.range_inclusion,
    show ⇑d.symm = ⇑d.toEquiv.symm from rfl, Equiv.image_symm_eq_preimage] at hb
  exact hb.congr fun x _ ↦ d.symm_apply_eq.mpr (he x).symm

end TauCeti.AlgebraicGeometry.projectiveLine
