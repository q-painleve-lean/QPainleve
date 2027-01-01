/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.ClassGroup
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.SelfIntersection
public import QPainleve.Geometry.Toric.Algebraic.Surface.CyclicOrder.Basic
public import TauCeti.Geometry.Toric.Algebraic.Surface.RayCycle

/-!
# Ray cycles of complete regular rank-two fans

A positively oriented cyclic ray numbering of a complete regular rank-two fan packages directly as
a `TauCeti.Toric.RayCycle` for the basis determinant `b.det`, making Tau Ceti's toric surface
intersection theory and boundary-orthogonal coordinates immediately available on the fan.

## Main declarations

* `TauCeti.Toric.Fan.rayCycleOfCyclicRays`: builds a `TauCeti.Toric.RayCycle` from a positively
  oriented cyclic ray numbering of a fan.
* `TauCeti.Toric.Fan.exists_rayCycle`: every complete regular rank-two fan admits a `RayCycle`
  bijecting onto its rays with consecutive rays sharing a cone.
* `TauCeti.Toric.Fan.rayBoundarySelfIntersection_eq_neg_wallCoeff`: the geometric boundary
  self-intersection `D_j²` equals `-wallCoeff j`.
* `TauCeti.Toric.Fan.rayCycleClassGroupEquivPicard`: identifies `ClassGroup c.ray` with the
  additive Picard group of the toric scheme over any Noetherian UFD.
* `TauCeti.Toric.Fan.intersectionBilinForm_rayCycleClassGroupEquivPicard`: the Picard equivalence
  is an isometry between Tau Ceti's `RayCycle.classIntersectionForm` and the geometric
  intersection pairing `Chow.intersectionBilinForm`.
-/

public section

open AlgebraicGeometry Multiplicative
open TauCeti.AlgebraicGeometry (LineBundleClass)
open TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.Toric.Fan

universe u

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- Package a positively oriented cyclic numbering of the rays of a rank-two fan as a
`TauCeti.Toric.RayCycle` with respect to the basis determinant `b.det`. -/
noncomputable def rayCycleOfCyclicRays (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1) :
    RayCycle b.det n (ZMod n) where
  ray j := (u j).primitiveGenerator
  det_succ j := by
    rw [← b.detDualEquiv_apply, vadd_eq_add, add_comm]
    exact hu j

@[simp]
theorem rayCycleOfCyclicRays_apply (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1)
    (j : ZMod n) :
    rayCycleOfCyclicRays b u hu j = (u j).primitiveGenerator := (rfl)

/-- Every complete regular rank-two fan admits a `TauCeti.Toric.RayCycle` whose vectors are the
primitive ray generators of `Φ` in counterclockwise cyclic order, with consecutive rays spanning
a cone of `Φ`. -/
theorem exists_rayCycle (b : Module.Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) :
    ∃ (n : ℕ) (_ : NeZero n) (u : ZMod n ≃ Φ.Ray) (c : RayCycle b.det n (ZMod n)),
      (∀ j, c j = (u j).primitiveGenerator) ∧
      ∀ j, ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ := by
  obtain ⟨n, hn, u, hu⟩ := exists_cyclicRayNumbering b hΦ hc
  exact ⟨n, hn, u, rayCycleOfCyclicRays b u (fun j ↦ (hu j).1), fun _ ↦ rfl, fun j ↦ (hu j).2⟩

section GeometricComparison

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- The geometric self-intersection of a toric boundary component equals minus the wall
coefficient of the associated `RayCycle`. -/
theorem rayBoundarySelfIntersection_eq_neg_wallCoeff (k : Type u) [Field k]
    [(Φ.finiteFanScheme k).IsProjectiveOver k]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) (j : ZMod n) :
    Φ.rayBoundarySelfIntersection k hΦ (u j) =
      -(Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).wallCoeff j := by
  have hp := hu (j - 1)
  rw [sub_add_cancel] at hp
  rw [rayBoundarySelfIntersection_eq_neg_det_of_neighbors k b hΦ hc hp (hu j),
    RayCycle.wallCoeff_def, rayCycleOfCyclicRays_apply, rayCycleOfCyclicRays_apply,
    b.detDualEquiv_apply, vadd_eq_add, vadd_eq_add, add_comm (-1 : ZMod n), ← sub_eq_add_neg,
    add_comm (1 : ZMod n)]

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
  [Nonempty Φ.cones]

/-- Identify the combinatorial class group of a positively oriented cyclic ray numbering with the
Picard group of the regular toric scheme over a Noetherian factorial domain. -/
noncomputable def rayCycleClassGroupEquivPicard (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1) :
    Toric.ClassGroup (Φ.rayCycleOfCyclicRays b u hu).ray ≃ₗ[ℤ]
      Additive (LineBundleClass (Φ.finiteFanScheme R)) :=
  (Toric.ClassGroup.congr (v := (Φ.rayCycleOfCyclicRays b u hu).ray) u
      (fun j ↦ (rayCycleOfCyclicRays_apply b u hu j).symm)).trans
    (hΦ.classGroupAddEquivLineBundleClass R).toIntLinearEquiv

/-- On a divisor representative, `rayCycleClassGroupEquivPicard` evaluates via
`rayChartDivisorToPicard` after reindexing by `u`. -/
@[simp]
theorem rayCycleClassGroupEquivPicard_divisorClass (hΦ : Φ.IsRegular)
    (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1)
    (a : ZMod n → ℤ) :
    Φ.rayCycleClassGroupEquivPicard R hΦ b u hu
        (Toric.divisorClass (Φ.rayCycleOfCyclicRays b u hu).ray a) =
      Φ.rayChartDivisorToPicard R hΦ (a ∘ u.symm) := by
  rw [rayCycleClassGroupEquivPicard, LinearEquiv.trans_apply, Toric.ClassGroup.congr_divisorClass,
    AddEquiv.coe_toIntLinearEquiv,
    ← Φ.rayChartDivisorToPicard_eq_classGroupAddEquivLineBundleClass R hΦ]

/-- The `j`-th boundary class `[D_j]` of the ray cycle maps to the prime divisor class of the
ray `u j`. -/
@[simp]
theorem rayCycleClassGroupEquivPicard_rayDivisorClass (hΦ : Φ.IsRegular)
    (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1)
    (j : ZMod n) :
    letI := hΦ.uniqueFactorizationMonoid_stalk R
    Φ.rayCycleClassGroupEquivPicard R hΦ b u hu
        ((Φ.rayCycleOfCyclicRays b u hu).rayDivisorClass j) =
      Additive.ofMul (LineBundleClass.primeDivisorClass (Φ.rayGenericPoint R (u j))) := by
  classical
  have := hΦ.uniqueFactorizationMonoid_stalk R
  rw [RayCycle.rayDivisorClass_eq_divisorClass_single,
    rayCycleClassGroupEquivPicard_divisorClass]
  have hcomp : (Pi.single j (1 : ℤ) : ZMod n → ℤ) ∘ u.symm = Pi.single (u j) 1 := by
    ext ρ
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  rw [hcomp, Φ.rayChartDivisorToPicard_single R hΦ (u j) 1, one_zsmul]

/-- The combinatorial anticanonical class `RayCycle.anticanonicalClass` maps to the sum of the
prime boundary divisor classes on the toric scheme. -/
theorem rayCycleClassGroupEquivPicard_anticanonicalClass (hΦ : Φ.IsRegular)
    (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1) :
    letI := hΦ.uniqueFactorizationMonoid_stalk R
    Φ.rayCycleClassGroupEquivPicard R hΦ b u hu
        (Φ.rayCycleOfCyclicRays b u hu).anticanonicalClass =
      ∑ j : ZMod n,
        Additive.ofMul (LineBundleClass.primeDivisorClass (Φ.rayGenericPoint R (u j))) := by
  let := hΦ.uniqueFactorizationMonoid_stalk R
  rw [RayCycle.anticanonicalClass_eq_sum_rayDivisorClass, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Φ.rayCycleClassGroupEquivPicard_rayDivisorClass R hΦ b u hu j

/-- **Picard intersection isometry.** For a complete regular toric surface over a field,
`rayCycleClassGroupEquivPicard` identifies Tau Ceti's combinatorial intersection form
`RayCycle.classIntersectionForm` with the geometric Picard intersection form
`Chow.intersectionBilinForm`. -/
theorem intersectionBilinForm_rayCycleClassGroupEquivPicard (k : Type u) [Field k]
    [(Φ.finiteFanScheme k).IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme k ↘ Spec (.of k))]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (H₁ H₂ : Toric.ClassGroup (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).ray) :
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
    let e := Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1)
    intersectionBilinForm k (Φ.finiteFanScheme k) (e H₁) (e H₂) =
      c.classIntersectionForm hN H₁ H₂ := by
  classical
  dsimp only
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  let e := Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1)
  obtain ⟨a, rfl⟩ := Toric.divisorClass_surjective H₁
  obtain ⟨d, rfl⟩ := Toric.divisorClass_surjective H₂
  have hexp : Toric.divisorClass c.ray a = ∑ j : ZMod n, a j • c.rayDivisorClass j := by
    conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsingle : (Pi.single j (a j) : ZMod n → ℤ) = a j • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hsingle, map_zsmul, RayCycle.rayDivisorClass_eq_divisorClass_single]
  rw [RayCycle.classIntersectionForm_divisorClass, RayCycle.divisorIntersectionForm_apply,
    hexp, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
    rayCycleClassGroupEquivPicard_divisorClass, rayCycleClassGroupEquivPicard_rayDivisorClass]
  have hp := hu (j - 1)
  rw [sub_add_cancel] at hp
  have hsingle := Φ.intersectionBilinForm_rayChartDivisorToPicard_single k hΦ b hc (d ∘ u.symm)
    hp (hu j)
  rw [Φ.rayChartDivisorToPicard_single k hΦ (u j) 1, one_zsmul] at hsingle
  rw [hsingle, rayBoundarySelfIntersection_eq_neg_wallCoeff k hΦ hc b u hu j]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, RayCycle.divisorDegree_apply,
    vadd_eq_add, add_comm (-1 : ZMod n), ← sub_eq_add_neg, add_comm (1 : ZMod n)]
  ring

/-- The combinatorial intersection degrees `RayCycle.classDegree` agree with the geometric
intersection numbers against the prime boundary divisor classes. -/
theorem classDegree_eq_intersectionBilinForm (k : Type u) [Field k]
    [(Φ.finiteFanScheme k).IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme k ↘ Spec (.of k))]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (H : Toric.ClassGroup (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).ray) (j : ZMod n) :
    letI : Module.Free ℤ N := Module.Free.of_basis b
    letI := hΦ.uniqueFactorizationMonoid_stalk k
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).classDegree hN H j =
      intersectionBilinForm k (Φ.finiteFanScheme k)
        (Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1) H)
        (Additive.ofMul (LineBundleClass.primeDivisorClass (Φ.rayGenericPoint k (u j)))) := by
  dsimp only
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  rw [← RayCycle.classIntersectionForm_rayDivisorClass_right _ hN H j,
    ← Φ.intersectionBilinForm_rayCycleClassGroupEquivPicard k hΦ hc b u hu H _,
    Φ.rayCycleClassGroupEquivPicard_rayDivisorClass k hΦ b u _ j]

/-- Package `rayCycleClassGroupEquivPicard` as an isometry between Tau Ceti's combinatorial
intersection form `RayCycle.classIntersectionForm` and the geometric Picard intersection form
`Chow.intersectionBilinForm`. -/
noncomputable def rayCyclePicardIsometry (k : Type u) [Field k]
    [(Φ.finiteFanScheme k).IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme k ↘ Spec (.of k))]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    ((Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).classIntersectionForm hN).IsometryEquiv
      (intersectionBilinForm k (Φ.finiteFanScheme k)) :=
  { toLinearEquiv := Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1)
    map_app' := fun H₁ H₂ ↦
      Φ.intersectionBilinForm_rayCycleClassGroupEquivPicard k hΦ hc b u hu H₁ H₂ }

@[simp]
theorem rayCyclePicardIsometry_toLinearEquiv (k : Type u) [Field k]
    [(Φ.finiteFanScheme k).IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme k ↘ Spec (.of k))]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    (Φ.rayCyclePicardIsometry k hΦ hc b u hu).toLinearEquiv =
      Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1) :=
  (rfl)

@[simp]
theorem rayCyclePicardIsometry_apply (k : Type u) [Field k]
    [(Φ.finiteFanScheme k).IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme k ↘ Spec (.of k))]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (H : Toric.ClassGroup (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).ray) :
    Φ.rayCyclePicardIsometry k hΦ hc b u hu H =
      Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1) H :=
  (rfl)

end GeometricComparison

end TauCeti.Toric.Fan
