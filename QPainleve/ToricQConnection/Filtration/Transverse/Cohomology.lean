/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Polynomial
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
public import TauCeti.Algebra.Algebra.Tower

/-!
# Cohomology for transverse projections

A single surjective cut suffices. The two directions of the Laurent
action propagate approximation separately on the positive and negative
rays, for arbitrary cuts. The only remaining obstruction to simultaneous
approximation is the difference of the two lifts on the overlap.
-/

public noncomputable section

open scoped Pointwise
open CategoryTheory Function LinearMap Module Submodule LaurentPolynomial
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

section

variable {ι : Type*} [Finite ι] {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "L" => transverseLattices ha hex hD hq he hu hf hp hx hb c
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))

theorem forall_mem_iff_mem_transverseLattices_chart_zero (s : M) :
    letI := act
    (∀ i, 0 < x (v i) → s ∈ P i (c i)) ↔ s ∈ (L).chart 0 := by
  let := act
  rw [← SetLike.mem_coe (p := (L).chart 0), coe_transverseLattices_chart,
    ite_eq_left rfl]
  rfl

theorem forall_mem_iff_mem_transverseLattices_chart_one (s : M) :
    letI := act
    (∀ i, ¬0 < x (v i) → s ∈ P i (c i)) ↔ s ∈ (L).chart 1 := by
  let := act
  rw [← SetLike.mem_coe (p := (L).chart 1), coe_transverseLattices_chart,
    ite_eq_right one_ne_zero]
  simp only [Set.mem_ofPred_eq, not_lt, fun i ↦ le_iff_lt_or_eq (a := x (v i)) (b := 0), hb,
    or_false]

end

variable {ι : Type*} [Finite ι] {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "L" => transverseLattices ha hex hD hq he hu hf hp hx hb c
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "A" => fun i ↦ P i (c i)
local notation "pos" => fun i ↦ 0 < x (v i)

/-- The untwisted projective-line bundle at cut `c`. -/
abbrev transverseBundle : FiniteLocallyFreeSheaf (projectiveLine R) :=
  letI := act
  PolynomialLattices.bundle L

local notation "E" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb c)

local notation "h₀" =>
  forall_mem_iff_mem_transverseLattices_chart_zero ha hex hD hq he hu hf hp hx hb c
local notation "h₁" =>
  forall_mem_iff_mem_transverseLattices_chart_one ha hex hD hq he hu hf hp hx hb c
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)

/-- Global sections are exactly the simultaneous lower bounds. -/
def cohomologyZeroEquivIntersectionStep :
    Cohomology E 0 ≃ₗ[R] intersectionStep P c := by
  let := act
  have := tower
  exact (L).cohomologyZeroEquivKer A pos h₀ h₁ ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [← filtrationDiagonal_def P, ker_filtrationDiagonal])

theorem cohomologyZeroEquivIntersectionStep_def :
    letI := act
    letI := tower
    cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c =
      (L).cohomologyZeroEquivKer A pos h₀ h₁ ≪≫ₗ
        LinearEquiv.ofEq _ _ (by rw [← filtrationDiagonal_def P, ker_filtrationDiagonal]) := by rfl

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

@[simp] theorem cohomologyZeroEquivIntersectionStep_apply (s : Cohomology E 0) :
    letI := act
    (cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c s).val =
      (L).gluedLaurentEquiv ((E).presheaf.map (U).leTop.op (cohomologyZeroEquiv E s)) := by
  let := act
  have := tower
  exact (L).cohomologyZeroEquivKer_apply A pos h₀ h₁ s

@[simp] theorem cohomologyZeroEquivIntersectionStep_symm_apply (w : intersectionStep P c) :
    letI := act
    (E).presheaf.map (U).leTop.op (cohomologyZeroEquiv E
      ((cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c).symm w)) =
        (L).gluedLaurentEquiv.symm w.val := by
  let := act
  rw [LinearEquiv.eq_symm_apply,
    ← cohomologyZeroEquivIntersectionStep_apply ha hex hD hq he hu hf hp hx hb c,
    LinearEquiv.apply_symm_apply]

local notation "block(" p ")" => surjective_pi_mkQ_of_positive_character hD
  (e := @Subtype.val ι p) Subtype.val_injective (w := fun i ↦ v (Subtype.val i))
  (fun i ↦ he i) (fun i ↦ ha i)
local notation "su" => block(pos) x (fun i ↦ Subtype.property i) (fun i ↦ c i)
local notation "sv" => block(fun i ↦ ¬0 < x (v i)) (-x)
  (fun i ↦ neg_pos.mpr (lt_of_le_of_ne (not_lt.mp (Subtype.property i)) (hb i))) (fun i ↦ c i)

/-- The diagonal cokernel at any cut measures the failure of sections
on the two charts to glue. -/
def cokernelFiltrationDiagonalEquiv :
    ((∀ i, M ⧸ P i (c i)) ⧸ range (filtrationDiagonal P c)) ≃ₗ[R] Cohomology E 1 := by
  let := act
  have := tower
  exact (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (filtrationDiagonal_def P c))) ≪≫ₗ
    (L).cokernelEquivCohomologyOne A pos h₀ h₁ su sv

theorem cokernelFiltrationDiagonalEquiv_def :
    letI := act
    letI := tower
    cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb c =
      (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (filtrationDiagonal_def P c))) ≪≫ₗ
        (L).cokernelEquivCohomologyOne A pos h₀ h₁ su sv := by rfl

attribute [local instance] Scheme.algebraOfOver

/-- On representatives the obstruction is the boundary of the negative
lift minus the positive lift, in the common Laurent coordinate. -/
theorem cokernelFiltrationDiagonalEquiv_mk (w z : M) (y : ∀ i, M ⧸ P i (c i))
    (hw : ∀ i, 0 < x (v i) → (P i (c i)).mkQ w = y i)
    (hz : ∀ i, x (v i) < 0 → (P i (c i)).mkQ z = y i) :
    letI := act
    cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb c (Submodule.Quotient.mk y) =
      mayerVietorisBoundaryLinear E D(0) D(1) (basicOpen_coord_sup_eq_top R)
        ((L).gluedLaurentEquiv.symm (z - w)) := by
  let := act
  have := tower
  rw [cokernelFiltrationDiagonalEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact (L).cokernelEquivCohomologyOne_mk A pos h₀ h₁ su sv w z y hw
    (fun i hi ↦ hz i (lt_of_le_of_ne (not_lt.mp hi) (hb i)))

/-- The inverse sends a boundary to the principal parts of its Laurent
section on the negative rays, with zero entries on the positive rays. -/
@[simp] theorem cokernelFiltrationDiagonalEquiv_symm_boundary (s : Γ(E, U)) :
    letI := act
    (cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb c).symm
      (mayerVietorisBoundaryLinear E D(0) D(1) (basicOpen_coord_sup_eq_top R) s) =
        Submodule.Quotient.mk (fun i ↦
          if x (v i) < 0 then (P i (c i)).mkQ ((L).gluedLaurentEquiv s) else 0) := by
  let := act
  have := tower
  rw [cokernelFiltrationDiagonalEquiv, LinearEquiv.symm_trans_apply,
    PolynomialLattices.cokernelEquivCohomologyOne_symm_boundary, toCokernelPi_apply,
    LinearEquiv.symm_apply_eq, Submodule.quotEquivOfEq_mk]
  congr 1
  funext i
  have := hb i
  split_ifs <;> first | rfl | omega

/-- Vanishing of first cohomology tests simultaneous approximation at `c`. -/
theorem surjective_filtrationDiagonal_iff_cohomologyOne :
    Surjective (filtrationDiagonal P c) ↔ Subsingleton (Cohomology E 1) := by
  let := act
  have := tower
  rw [filtrationDiagonal_def]
  exact (L).surjective_iff_subsingleton_cohomologyOne A pos h₀ h₁ su sv

/-- All weaker bounds than the reference cut have vanishing first cohomology. -/
theorem subsingleton_cohomologyOne_of_le (hc : c ≤ d) :
    Subsingleton (Cohomology E 1) := by
  apply (surjective_filtrationDiagonal_iff_cohomologyOne ha hex hD hq he hu hf hp hx hb c).mp
  rw [filtrationDiagonal_def]
  exact Subquotient.surjective_pi_mkQ_of_le A (fun i ↦ P i (d i))
    (fun i ↦ ha i (hc i)) (by rw [← filtrationDiagonal_def P]; exact hD)

/-- The relative diagonal rank can be read on the glued bundle. -/
theorem hasDiagonalRank_iff_transverseBundle (r : ℕ) :
    HasDiagonalRank A r ↔ Subsingleton (Cohomology E 1) ∧
      Module.Finite R (Cohomology E 0) ∧ Module.Projective R (Cohomology E 0) ∧
        ∀ z : PrimeSpectrum R, rankAtStalk (Cohomology E 0) z = r := by
  let := act
  have := tower
  exact (L).hasDiagonalRank_iff A pos h₀ h₁ su sv r

end QPainleve.IntegralTorus
