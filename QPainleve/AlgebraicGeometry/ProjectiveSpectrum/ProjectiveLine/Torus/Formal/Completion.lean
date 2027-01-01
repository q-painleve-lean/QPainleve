/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Chart
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Completion

/-!
# Recovering a formal factor from a bound on torus sections

In either chart, impose a lattice condition after a surjective
projection from the punctured module. Completing just those sections
recovers the specified lattice in the factor. Neither regularity on
the chart nor injectivity of the projected expansion is needed.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Polynomial
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules) (i : Fin 2)

/-- Polynomial scalars on the overlap in the coordinate of chart `i`. -/
@[instance_reducible] def torusPolynomialModuleAt : Module R[X] Γ(M, U) :=
  letI := laurentModuleAt R M i
  Module.compHom _ (algebraMap R[X] R[T;T⁻¹])

theorem torusPolynomialModuleAt_smul (p : R[X]) (x : Γ(M, U)) :
    letI := torusPolynomialModuleAt R M i
    p • x = torusCoordinateAlgEquiv R i (Polynomial.toLaurent p) • x := by
  let := laurentModuleAt R M i
  exact laurentModuleAt_smul R M i _ x

variable {M} {A : Type*} [AddCommGroup A] [Module R⟦X⟧ A] [Module R⸨X⸩ A]
    [IsScalarTower R⟦X⟧ R⸨X⸩ A]
    (π : torusExpansionModule R M i →ₗ[R⸨X⸩] A) (L : Submodule R⟦X⟧ A)

local notation "act(" V ")" => Module.compHom V (algebraMap R[X] R⟦X⟧)
local notation "laur(" V ")" => Module.compHom V (algebraMap R[T;T⁻¹] R⸨X⸩)
local notation "I" => Ideal.span {(Polynomial.X : R[X])}

local notation "j" => LinearMap.comp (LinearMap.restrictScalars R[T;T⁻¹] π)
  (torusExpansion R M i)

/-- The polynomial submodule cut out by a single projected lattice bound. -/
def torusLatticePreimage :
    letI := torusPolynomialModuleAt R M i
    Submodule R[X] Γ(M, U) := by
  let := laurentModuleAt R M i
  let := torusPolynomialModuleAt R M i
  let := laur(A)
  let := act(A)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ A
  have := IsScalarTower.of_compHom R[X] R[T;T⁻¹] Γ(M, U)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ A
  have := isScalarTower_of_laurentSeries R A
  exact (L.restrictScalars R[X]).comap ((j).restrictScalars R[X])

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

variable (hp : Function.Surjective π) (hL : span R⸨X⸩ (L : Set A) = ⊤)

include hp hL

omit [IsScalarTower R⟦X⟧ R⸨X⸩ A] in
private theorem span_eq_span_projected :
    letI := laurentModuleAt R M i
    letI := laur(A)
    letI := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ A
    span R⸨X⸩ (L : Set A) = span R⸨X⸩ (Set.range j) := by
  let := laurentModuleAt R M i
  let := laur(A)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ A
  rw [show Set.range (j) = π '' Set.range (torusExpansion R M i) from
    Set.range_comp π (torusExpansion R M i),
    ← map_span, (isBaseChange_torusExpansion R M i).span_range_eq_top, Submodule.map_top,
    LinearMap.range_eq_top.mpr hp, hL]

variable [IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) L]

/-- At either end, completing the polynomial preimage recovers the complete
lattice in the projected factor. -/
def torusLatticeCompletionEquiv (hp : Function.Surjective π)
    (hL : span R⸨X⸩ (L : Set A) = ⊤) :
    letI := torusPolynomialModuleAt R M i
    letI := act(↥L)
    AdicCompletion I (torusLatticePreimage R i π L) ≃ₗ[R[X]] L := by
  let := laurentModuleAt R M i
  let := torusPolynomialModuleAt R M i
  let := laur(A)
  let := act(A)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ A
  have := IsScalarTower.of_compHom R[X] R[T;T⁻¹] Γ(M, U)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ A
  have := isScalarTower_of_laurentSeries R A
  exact LinearMap.laurentCompletionEquiv (span_eq_span_projected R i hp hL)

@[simp] theorem torusLatticeCompletionEquiv_of (x : torusLatticePreimage R i π L) :
    letI := torusPolynomialModuleAt R M i
    (torusLatticeCompletionEquiv R i hp hL (AdicCompletion.of _ _ x) : A) =
      π (torusExpansion R M i x) := by
  let := laurentModuleAt R M i
  let := torusPolynomialModuleAt R M i
  let := laur(A)
  let := act(A)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ A
  have := IsScalarTower.of_compHom R[X] R[T;T⁻¹] Γ(M, U)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ A
  have := isScalarTower_of_laurentSeries R A
  exact LinearMap.laurentCompletionEquiv_of (span_eq_span_projected R i hp hL) x

/-- The comparison respects maps between the constrained section
modules and the formal factors. Agreement on sections suffices. -/
theorem torusLatticeCompletionEquiv_map {N : (projectiveLine R).Modules} {B : Type*}
    [AddCommGroup B] [Module R⟦X⟧ B] [Module R⸨X⸩ B] [IsScalarTower R⟦X⟧ R⸨X⸩ B]
    {ρ : torusExpansionModule R N i →ₗ[R⸨X⸩] B} {K : Submodule R⟦X⟧ B}
    [IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K]
    (hr : Function.Surjective ρ) (hK : span R⸨X⸩ (K : Set B) = ⊤)
    (b : A →ₗ[R⸨X⸩] B) (hb : Set.MapsTo b L K) :
    letI := torusPolynomialModuleAt R M i
    letI := torusPolynomialModuleAt R N i
    ∀ (u : torusLatticePreimage R i π L →ₗ[R[X]] torusLatticePreimage R i ρ K),
      (∀ y, ρ (torusExpansion R N i (u y)) = b (π (torusExpansion R M i y))) →
      ∀ x, (torusLatticeCompletionEquiv R i hr hK (AdicCompletion.map I u x) : B) =
        b (torusLatticeCompletionEquiv R i hp hL x) := by
  let := laurentModuleAt R M i
  let := torusPolynomialModuleAt R M i
  let := laur(A)
  let := act(A)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ A
  have := IsScalarTower.of_compHom R[X] R[T;T⁻¹] Γ(M, U)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ A
  have := isScalarTower_of_laurentSeries R A
  let := laurentModuleAt R N i
  let := torusPolynomialModuleAt R N i
  let := laur(B)
  let := act(B)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ B
  have := IsScalarTower.of_compHom R[X] R[T;T⁻¹] Γ(N, U)
  have := IsScalarTower.of_compHom R[X] R⟦X⟧ B
  have := isScalarTower_of_laurentSeries R B
  intro u he x
  let d : L.restrictScalars R[X] →ₗ[R[X]] K.restrictScalars R[X] :=
    (b.restrictScalars R⟦X⟧ |>.restrictScalars R[X]).restrict (fun _ hx ↦ hb hx)
  exact congrArg Subtype.val (LinearMap.laurentCompletionEquiv_map
    (span_eq_span_projected R i hp hL) (span_eq_span_projected R i hr hK) u d he x)

/-- Completion preserves the inclusion of two bounds. Its image is
exactly the smaller lattice inside the recovered larger one. -/
theorem bijOn_map_inclusion_torusLatticePreimage
    {K : Submodule R⟦X⟧ A} [IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) K]
    (hK : span R⸨X⸩ (K : Set A) = ⊤) (h : L ≤ K) :
    letI := torusPolynomialModuleAt R M i
    Set.BijOn (AdicCompletion.map I (inclusion (torusLatticePreimage_mono R i π h)))
      Set.univ {x | (torusLatticeCompletionEquiv R i hp hK x : A) ∈ L} := by
  let := torusPolynomialModuleAt R M i
  let f := AdicCompletion.map I (inclusion (torusLatticePreimage_mono R i π h))
  let e := torusLatticeCompletionEquiv R i hp hL
  let d := torusLatticeCompletionEquiv R i hp hK
  have he (x) : (d (f x) : A) = e x :=
    torusLatticeCompletionEquiv_map R i hp hL hp hK LinearMap.id (fun _ hx ↦ h hx)
      (inclusion (torusLatticePreimage_mono R i π h)) (fun _ ↦ rfl) x
  refine ⟨fun x _ ↦ show (d (f x) : A) ∈ L from (he x).symm ▸ (e x).property, ?_, ?_⟩
  · intro x _ y _ hxy
    apply e.injective
    exact Subtype.ext ((he x).symm.trans ((congrArg (fun z ↦ (d z : A)) hxy).trans (he y)))
  · intro y hy
    obtain ⟨x, hx⟩ := e.surjective ⟨d y, hy⟩
    exact ⟨x, Set.mem_univ _, d.injective (Subtype.ext ((he x).trans (congrArg Subtype.val hx)))⟩

end TauCeti.AlgebraicGeometry.projectiveLine
