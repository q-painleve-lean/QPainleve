/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.AlgebraicGeometry.Curves.Node.CycleAction
public import QPainleve.AlgebraicGeometry.Curves.Node.NumberedPrime
public import QPainleve.AlgebraicGeometry.Curves.Node.Reindex
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Basic
public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical
public import TauCeti.Algebra.Module.Submodule.Saturation

import QPainleve.AlgebraicGeometry.Chow.Nef.Basic
import QPainleve.AlgebraicGeometry.LogCalabiYau.Period.Isometry
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

/-!
# Numbered surface pairs and log Calabi–Yau cycle pairs

A `NumberedSurfacePair` equips a `SurfacePair` with a prestable boundary and a cyclic numbering of
its components, nodes, and branch orientations. A `CyclePair` (Looijenga pair) further records that
the ambient surface is rational and that the boundary is anticanonical (`ω_Y(D) ≅ 𝒪_Y`).

Because `SurfacePair.boundary` is definitionally `boundaryIdeal.subscheme`, the cycle numbering
acts directly on the boundary subscheme and prime divisors without any auxiliary image-boundary
isomorphism.

## Main declarations

* `QPainleve.SurfacePair.boundaryOrthogonal`: the orthogonal complement `D^⊥ ⊆ Pic(Y)`.
* `QPainleve.NumberedSurfacePair`: a `SurfacePair` with a prestable boundary and cyclic numbering,
  together with dihedral reindexing (`reverse`, `rotate`, `reindex`) and `boundaryPrime`.
* `QPainleve.CyclePair`: a rational anticanonical `NumberedSurfacePair` (Looijenga pair), together
  with `ofIsLogCalabiYauPair`, `IsRootFree`, and `IsNefSquareZero`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DihedralGroup Order TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

universe u

namespace QPainleve

variable (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]

local notation "S" => Spec (CommRingCat.of k)

open SurfacePair

/-- The orthogonal complement `D^⊥ ⊆ Pic(Y)` of the boundary components of a surface pair. -/
abbrev SurfacePair.boundaryOrthogonal {k : Type u} [Field k] (P : SurfacePair k) :
    Submodule ℤ (Additive (LineBundleClass P.surface)) :=
  P.boundaryIdeal.boundaryOrthogonal k

/-- The boundary orthogonal complement `D^⊥ ⊆ Pic(Y)` is saturated in `Pic(Y)`. -/
theorem SurfacePair.isClosed_saturation_boundaryOrthogonal {k : Type u} [Field k]
    (P : SurfacePair k) :
    (Submodule.saturation (nonZeroDivisors ℤ)).IsClosed P.boundaryOrthogonal := by
  rw [Submodule.isClosed_saturation_iff]
  intro r hr x hx
  rw [SurfacePair.boundaryOrthogonal, Scheme.IdealSheafData.boundaryOrthogonal_def,
    LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
  intro y hy
  have h0 := hx y hy
  rw [map_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hr)

/-- The quotient `Pic(Y) / D^⊥` is torsion-free. -/
instance SurfacePair.isTorsionFree_quotient_boundaryOrthogonal {k : Type u} [Field k]
    (P : SurfacePair k) :
    Module.IsTorsionFree ℤ (Additive (LineBundleClass P.surface) ⧸ P.boundaryOrthogonal) :=
  Submodule.isClosed_saturation_nonZeroDivisors_iff.mp P.isClosed_saturation_boundaryOrthogonal

/-- A surface pair whose nodal boundary has numbered components, nodes, and branch orientations. -/
structure NumberedSurfacePair extends SurfacePair k where
  /-- The boundary is a prestable curve. -/
  [prestable : PrestableFamily (toSurfacePair.boundary ↘ S)]
  /-- Numbered components, nodes, and branch orientations of the boundary. -/
  cycle : Scheme.NodalCycleNumbering (k := k) (X := toSurfacePair.boundary)
    (Empty.elim : Empty → (toSurfacePair.boundary ↘ S).smoothLocus) n

namespace NumberedSurfacePair

attribute [instance] prestable

variable {k n} (P : NumberedSurfacePair k n) {Q : NumberedSurfacePair k n}

/-- Reverse the boundary orientation, keeping component zero fixed. -/
@[expose, simps toSurfacePair cycle]
def reverse : NumberedSurfacePair k n := { P with cycle := P.cycle.reverse }

@[simp]
theorem reverse_reverse : P.reverse.reverse = P :=
  congrArg (fun c ↦ { P with cycle := c }) P.cycle.reverse_reverse

/-- Start the boundary cycle at the old component `a`, keeping its branch orientation. -/
@[expose, simps toSurfacePair cycle]
def rotate (a : ZMod n) : NumberedSurfacePair k n := { P with cycle := P.cycle.rotate a }

/-- Reindex the boundary cycle by an element of the dihedral group `DihedralGroup n`. -/
@[expose, simps toSurfacePair cycle]
def reindex (g : DihedralGroup n) : NumberedSurfacePair k n :=
  { P with cycle := P.cycle.reindex g }

@[simp]
theorem reindex_r (a : ZMod n) : P.reindex (.r a) = P.rotate a :=
  congrArg (fun c ↦ { P with cycle := c }) (P.cycle.reindex_r a)

@[simp]
theorem reindex_sr (a : ZMod n) : P.reindex (.sr a) = (P.rotate (-a)).reverse :=
  congrArg (fun c ↦ { P with cycle := c }) (P.cycle.reindex_sr a)

@[simp]
theorem reindex_one : P.reindex 1 = P :=
  congrArg (fun c ↦ { P with cycle := c }) P.cycle.reindex_one

/-- Reindexing twice composes the dihedral group elements. -/
theorem reindex_reindex (g h : DihedralGroup n) :
    (P.reindex g).reindex h = P.reindex (g * h) :=
  congrArg (fun c ↦ { P with cycle := c }) (P.cycle.reindex_reindex g h)

@[simp]
theorem rotate_zero : P.rotate 0 = P := by
  simpa only [← reindex_r, ← DihedralGroup.one_def] using P.reindex_one

/-- Rotating twice adds the shift parameters. -/
theorem rotate_rotate (a b : ZMod n) : (P.rotate a).rotate b = P.rotate (a + b) := by
  simpa only [← reindex_r, DihedralGroup.r_mul_r] using P.reindex_reindex (.r a) (.r b)

/-- Reversing the boundary cycle is the dihedral reindexing by `sr 0`. -/
theorem reverse_eq_reindex : P.reverse = P.reindex (.sr 0) := by
  rw [reindex_sr, neg_zero, rotate_zero]

@[simp]
theorem boundaryOrthogonal_reverse : P.reverse.boundaryOrthogonal = P.boundaryOrthogonal := (rfl)

@[simp]
theorem boundaryOrthogonal_rotate (a : ZMod n) :
    (P.rotate a).boundaryOrthogonal = P.boundaryOrthogonal := (rfl)

@[simp]
theorem boundaryOrthogonal_reindex (g : DihedralGroup n) :
    (P.reindex g).boundaryOrthogonal = P.boundaryOrthogonal := (rfl)

/-- Reversing the boundary numbering preserves the total boundary line bundle class. -/
theorem boundaryLineBundleClass_reverse :
    P.reverse.boundaryLineBundleClass = P.boundaryLineBundleClass := (rfl)

/-- Rotating the boundary numbering preserves the total boundary line bundle class. -/
theorem boundaryLineBundleClass_rotate (a : ZMod n) :
    (P.rotate a).boundaryLineBundleClass = P.boundaryLineBundleClass := (rfl)

/-- Reindexing the boundary numbering preserves the total boundary line bundle class. -/
theorem boundaryLineBundleClass_reindex (g : DihedralGroup n) :
    (P.reindex g).boundaryLineBundleClass = P.boundaryLineBundleClass := (rfl)

/-- The ambient codimension-one point of the numbered component of a Cartier boundary. -/
def boundaryPrime (j : ZMod n) : CodimensionOnePoint P.surface :=
  P.boundaryIdeal.boundaryPrimeEmbedding
    (P.cycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal j)

/-- Unfolding lemma for `boundaryPrime`. -/
theorem boundaryPrime_def (j : ZMod n) :
    P.boundaryPrime j = P.boundaryIdeal.boundaryPrimeEmbedding
      (P.cycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal j) := (rfl)

@[simp]
theorem boundaryPrime_mk {X : Scheme.{u}} [X.Over S] [IsIntegral X] [X.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (X ↘ S)] (D : X.IdealSheafData)
    [PrestableFamily (D.subscheme ↘ S)]
    (A : Scheme.NodalCycleNumbering (k := k) (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n) (j : ZMod n) :
    letI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
    (NumberedSurfacePair.mk (SurfacePair.mk (k := k) X D) A).boundaryPrime j =
      D.boundaryPrimeEmbedding
        (A.boundaryPrimeEquiv (D.isEffectiveCartier_of_prestable (k := k)) j) := (rfl)

/-- On underlying points the boundary prime is the image of the component's generic point. -/
@[simp]
theorem coe_boundaryPrime (j : ZMod n) :
    (P.boundaryPrime j : P.surface) = P.boundaryι (P.cycle.componentGenericPoint j) := by
  rw [boundaryPrime, coe_boundaryPrimeEmbedding, NodalCycleNumbering.boundaryPrimeEquiv_apply_val]

/-- Reversal negates the label of each boundary prime. -/
@[simp]
theorem reverse_boundaryPrime (j : ZMod n) :
    P.reverse.boundaryPrime j = P.boundaryPrime (-j) := by
  apply Subtype.ext
  rw [P.reverse.coe_boundaryPrime, P.coe_boundaryPrime]
  exact congrArg P.boundaryι (P.cycle.reverse_componentGenericPoint j)

/-- Rotating the numbering shifts each boundary prime label by `a`. -/
@[simp]
theorem rotate_boundaryPrime (a j : ZMod n) :
    (P.rotate a).boundaryPrime j = P.boundaryPrime (j + a) := by
  apply Subtype.ext
  rw [(P.rotate a).coe_boundaryPrime, P.coe_boundaryPrime]
  have h : (P.cycle.rotate a).componentGenericPoint j = P.cycle.componentGenericPoint (j + a) := by
    rw [← P.cycle.reindex_r a, P.cycle.reindex_componentGenericPoint,
      DihedralGroup.cycleVertexPerm_r_apply]
  exact congrArg P.boundaryι h

/-- Reindexing permutes boundary primes by the vertex action of the dihedral element. -/
@[simp]
theorem reindex_boundaryPrime (g : DihedralGroup n) (j : ZMod n) :
    (P.reindex g).boundaryPrime j = P.boundaryPrime (cycleVertexPerm g j) := by
  apply Subtype.ext
  rw [(P.reindex g).coe_boundaryPrime, P.coe_boundaryPrime]
  exact congrArg P.boundaryι (P.cycle.reindex_componentGenericPoint g j)

/-- Under a pair isomorphism, the ambient prime follows the forward dihedral action. -/
theorem map_boundaryPrime (e : P.pair ≅ Q.pair) (j : ZMod n) :
    CodimensionOnePoint.mapOfIsOpenImmersion (surfaceIso e).hom (P.boundaryPrime j) =
      Q.boundaryPrime
        (cycleVertexPerm ((boundaryIso e).boundaryCycleAction P.cycle Q.cycle) j) := by
  apply Subtype.ext
  simp only [CodimensionOnePoint.coe_mapOfIsOpenImmersion, coe_boundaryPrime]
  rw [← Scheme.Hom.comp_apply, ← boundaryIso_hom_comp, Scheme.Hom.comp_apply]
  exact congrArg Q.boundaryι ((boundaryIso e).apply_componentGenericPoint P.cycle Q.cycle j)

/-- Distinct labels give distinct ambient prime divisors. -/
theorem boundaryPrime_injective : Function.Injective P.boundaryPrime :=
  P.boundaryIdeal.boundaryPrimeEmbedding.injective.comp
    (P.cycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal).injective

/-- The numbering enumerates exactly the prime divisors supported on the boundary. -/
theorem mem_range_boundaryPrime_iff (x : CodimensionOnePoint P.surface) :
    x ∈ Set.range P.boundaryPrime ↔ (x : P.surface) ∈ P.boundaryIdeal.support :=
  (P.cycle.mem_support_iff_mem_range_numberedPrime P.isEffectiveCartier_boundaryIdeal x).symm

/-- The total boundary line bundle class is the sum of its numbered boundary prime divisor
classes in `Pic(Y)`. -/
theorem ofMul_boundaryLineBundleClass_eq_sum :
    Additive.ofMul P.boundaryLineBundleClass =
      ∑ j : ZMod n, Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j)) := by
  let : IsReduced P.boundary :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := P.boundary ↘ S)).isReduced
  simpa only [Function.Embedding.coeFn_mk] using
    P.isEffectiveCartier_boundaryIdeal.ofMul_inv_toInvertibleSheaf_eq_sum_primeDivisorClass
      ⟨P.boundaryPrime, P.boundaryPrime_injective⟩
      (fun x ↦ (P.mem_range_boundaryPrime_iff x).symm)

/-- The two numbered prime divisors meet exactly at the nodes joining their labels. -/
theorem closure_boundaryPrime_inter_of_ne {a b : ZMod n} (hab : a ≠ b) :
    closure {(P.boundaryPrime a : P.surface)} ∩ closure {(P.boundaryPrime b : P.surface)} =
      P.cycle.ambientNode '' {e | (e = a ∧ b = a + 1) ∨ (e = b ∧ a = b + 1)} := by
  simpa only [boundaryPrime, coe_boundaryPrimeEmbedding] using
    P.cycle.closure_boundaryPrime_inter_of_ne P.isEffectiveCartier_boundaryIdeal hab

/-- A Picard class lies in the boundary orthogonal complement precisely when it has intersection
number zero with every numbered boundary prime divisor. -/
theorem mem_boundaryOrthogonal_iff (x : Additive (LineBundleClass P.surface)) :
    x ∈ P.boundaryOrthogonal ↔
      ∀ j : ZMod n, Chow.intersectionBilinForm k P.surface
        (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) x = 0 :=
  P.cycle.mem_boundaryOrthogonal_iff P.isEffectiveCartier_boundaryIdeal x

/-- A Picard isometry matching the numbered boundary primes transports the boundary orthogonal
complement in both directions. -/
theorem isometry_mem_boundaryOrthogonal_iff {m : ℕ} [NeZero m]
    (Q : NumberedSurfacePair k m) (σ : ZMod n ≃ ZMod m)
    (e : (Chow.intersectionBilinForm k P.surface).IsometryEquiv
      (Chow.intersectionBilinForm k Q.surface))
    (h : ∀ j, e (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) =
      Additive.ofMul (LineBundleClass.primeDivisorClass (Q.boundaryPrime (σ j))))
    (x : Additive (LineBundleClass P.surface)) :
    e x ∈ Q.boundaryOrthogonal ↔ x ∈ P.boundaryOrthogonal :=
  P.cycle.isometry_mem_boundaryOrthogonal_iff Q.cycle P.isEffectiveCartier_boundaryIdeal
    Q.isEffectiveCartier_boundaryIdeal σ e h x

/-- A Picard isometry matching the numbered boundary primes restricts to a linear equivalence
between the boundary orthogonal complements. -/
def boundaryOrthogonalEquiv {m : ℕ} [NeZero m]
    (Q : NumberedSurfacePair k m) (σ : ZMod n ≃ ZMod m)
    (e : (Chow.intersectionBilinForm k P.surface).IsometryEquiv
      (Chow.intersectionBilinForm k Q.surface))
    (h : ∀ j, e (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) =
      Additive.ofMul (LineBundleClass.primeDivisorClass (Q.boundaryPrime (σ j)))) :
    P.boundaryOrthogonal ≃ₗ[ℤ] Q.boundaryOrthogonal :=
  e.toLinearEquiv.ofSubmodules P.boundaryOrthogonal Q.boundaryOrthogonal
    (P.cycle.map_boundaryOrthogonal_eq_of_isometry Q.cycle P.isEffectiveCartier_boundaryIdeal
      Q.isEffectiveCartier_boundaryIdeal σ e h)

@[simp]
theorem coe_boundaryOrthogonalEquiv_apply {m : ℕ} [NeZero m]
    (Q : NumberedSurfacePair k m) (σ : ZMod n ≃ ZMod m)
    (e : (Chow.intersectionBilinForm k P.surface).IsometryEquiv
      (Chow.intersectionBilinForm k Q.surface))
    (h : ∀ j, e (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) =
      Additive.ofMul (LineBundleClass.primeDivisorClass (Q.boundaryPrime (σ j))))
    (x : P.boundaryOrthogonal) :
    (P.boundaryOrthogonalEquiv Q σ e h x : Additive (LineBundleClass Q.surface)) = e x.val :=
  (rfl)

/-- A Picard isometry matching the numbered boundary primes restricts to an isometry between the
restricted intersection pairings on the boundary orthogonal complements. -/
def boundaryOrthogonalIsometry {m : ℕ} [NeZero m]
    (Q : NumberedSurfacePair k m) (σ : ZMod n ≃ ZMod m)
    (e : (Chow.intersectionBilinForm k P.surface).IsometryEquiv
      (Chow.intersectionBilinForm k Q.surface))
    (h : ∀ j, e (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) =
      Additive.ofMul (LineBundleClass.primeDivisorClass (Q.boundaryPrime (σ j)))) :
    ((Chow.intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal).IsometryEquiv
      ((Chow.intersectionBilinForm k Q.surface).restrict Q.boundaryOrthogonal) where
  toLinearEquiv := P.boundaryOrthogonalEquiv Q σ e h
  map_app' x y := e.map_app y.val x.val

@[simp]
theorem coe_boundaryOrthogonalIsometry_apply {m : ℕ} [NeZero m]
    (Q : NumberedSurfacePair k m) (σ : ZMod n ≃ ZMod m)
    (e : (Chow.intersectionBilinForm k P.surface).IsometryEquiv
      (Chow.intersectionBilinForm k Q.surface))
    (h : ∀ j, e (Additive.ofMul (LineBundleClass.primeDivisorClass (P.boundaryPrime j))) =
      Additive.ofMul (LineBundleClass.primeDivisorClass (Q.boundaryPrime (σ j))))
    (x : P.boundaryOrthogonal) :
    (P.boundaryOrthogonalIsometry Q σ e h x : Additive (LineBundleClass Q.surface)) = e x.val :=
  (rfl)

end NumberedSurfacePair

/-- A **log Calabi–Yau cycle pair** (Looijenga pair) over `k`: a smooth projective rational
surface equipped with an oriented, cyclically numbered prestable anticanonical boundary
(`ω_Y(D) ≅ 𝒪_Y`). -/
structure CyclePair extends NumberedSurfacePair k n where
  /-- The ambient surface is rational over `k`. -/
  [rational : Scheme.IsRationalOver (toSurfacePair.surface ↘ S)]
  /-- The boundary is anticanonical: `𝒪_Y(-D) ≅ ω_Y`. -/
  anticanonical :
    LineBundleClass.mk toNumberedSurfacePair.isEffectiveCartier_boundaryIdeal.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k toSurfacePair.surface 2)

namespace CyclePair

attribute [instance] rational

variable {k n}

/-- Two `CyclePair`s with the same underlying `NumberedSurfacePair` are equal. -/
@[ext]
theorem ext {P Q : CyclePair k n}
    (h : P.toNumberedSurfacePair = Q.toNumberedSurfacePair) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

variable (P : CyclePair k n)

/-- Construct a `CyclePair` from a rational two-dimensional `IsLogCalabiYauPair` equipped with
a prestable boundary cycle numbering. -/
@[expose, simps toNumberedSurfacePair]
def ofIsLogCalabiYauPair {X : Scheme.{u}} [X.Over S] [SmoothOfRelativeDimension 2 (X ↘ S)]
    [Scheme.IsRationalOver (X ↘ S)] {D : X.IdealSheafData} (hD : D.IsLogCalabiYauPair k 2)
    [PrestableFamily (D.subscheme ↘ S)]
    (A : Scheme.NodalCycleNumbering (k := k) (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n) : CyclePair k n where
  toSurfacePair := SurfacePair.ofIsLogCalabiYauPair hD
  cycle := A
  anticanonical := hD.mk_canonicalBundle.symm

/-- The ambient surface of `CyclePair.ofIsLogCalabiYauPair` is `X`. -/
theorem ofIsLogCalabiYauPair_surface {X : Scheme.{u}} [X.Over S]
    [SmoothOfRelativeDimension 2 (X ↘ S)] [Scheme.IsRationalOver (X ↘ S)]
    {D : X.IdealSheafData} (hD : D.IsLogCalabiYauPair k 2)
    [PrestableFamily (D.subscheme ↘ S)]
    (A : Scheme.NodalCycleNumbering (k := k) (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n) :
    (ofIsLogCalabiYauPair hD A).surface = X :=
  (rfl)

@[simp]
theorem ofIsLogCalabiYauPair_boundaryIdeal {X : Scheme.{u}} [X.Over S]
    [SmoothOfRelativeDimension 2 (X ↘ S)] [Scheme.IsRationalOver (X ↘ S)]
    {D : X.IdealSheafData} (hD : D.IsLogCalabiYauPair k 2)
    [PrestableFamily (D.subscheme ↘ S)]
    (A : Scheme.NodalCycleNumbering (k := k) (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n) :
    (ofIsLogCalabiYauPair hD A).boundaryIdeal = D :=
  (rfl)

@[simp]
theorem ofIsLogCalabiYauPair_cycle {X : Scheme.{u}} [X.Over S]
    [SmoothOfRelativeDimension 2 (X ↘ S)] [Scheme.IsRationalOver (X ↘ S)]
    {D : X.IdealSheafData} (hD : D.IsLogCalabiYauPair k 2)
    [PrestableFamily (D.subscheme ↘ S)]
    (A : Scheme.NodalCycleNumbering (k := k) (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ S).smoothLocus) n) :
    (ofIsLogCalabiYauPair hD A).cycle = A :=
  (rfl)

/-- Reverse the orientation of a cycle pair, keeping component zero fixed. -/
@[expose, simps toNumberedSurfacePair]
def reverse : CyclePair k n :=
  { P with toNumberedSurfacePair := P.toNumberedSurfacePair.reverse }

@[simp]
theorem reverse_reverse : P.reverse.reverse = P :=
  congrArg (fun c ↦ { P with cycle := c }) P.cycle.reverse_reverse

/-- Start the cycle pair at the old component `a`, keeping its branch orientation. -/
@[expose, simps toNumberedSurfacePair]
def rotate (a : ZMod n) : CyclePair k n :=
  { P with toNumberedSurfacePair := P.toNumberedSurfacePair.rotate a }

/-- Reindex a cycle pair by an element of `DihedralGroup n`. -/
@[expose, simps toNumberedSurfacePair]
def reindex (g : DihedralGroup n) : CyclePair k n :=
  { P with toNumberedSurfacePair := P.toNumberedSurfacePair.reindex g }

@[simp]
theorem reindex_r (a : ZMod n) : P.reindex (.r a) = P.rotate a :=
  congrArg (fun c ↦ { P with cycle := c }) (P.cycle.reindex_r a)

@[simp]
theorem reindex_sr (a : ZMod n) : P.reindex (.sr a) = (P.rotate (-a)).reverse :=
  congrArg (fun c ↦ { P with cycle := c }) (P.cycle.reindex_sr a)

@[simp]
theorem reindex_one : P.reindex 1 = P :=
  congrArg (fun c ↦ { P with cycle := c }) P.cycle.reindex_one

/-- Reindexing twice composes the dihedral group elements. -/
theorem reindex_reindex (g h : DihedralGroup n) :
    (P.reindex g).reindex h = P.reindex (g * h) :=
  congrArg (fun c ↦ { P with cycle := c }) (P.cycle.reindex_reindex g h)

@[simp]
theorem rotate_zero : P.rotate 0 = P := by
  simpa only [← reindex_r, ← DihedralGroup.one_def] using P.reindex_one

/-- Rotating twice adds the shift parameters. -/
theorem rotate_rotate (a b : ZMod n) : (P.rotate a).rotate b = P.rotate (a + b) := by
  simpa only [← reindex_r, DihedralGroup.r_mul_r] using P.reindex_reindex (.r a) (.r b)

/-- Reversing a cycle pair is the dihedral reindexing by `sr 0`. -/
theorem reverse_eq_reindex : P.reverse = P.reindex (.sr 0) := by
  rw [reindex_sr, neg_zero, rotate_zero]

/-- The total boundary line bundle class of a cycle pair is the anticanonical class `K⁻¹`. -/
theorem boundaryLineBundleClass_eq_canonical_inv :
    P.boundaryLineBundleClass = (LineBundleClass.mk (Scheme.canonicalBundle k P.surface 2))⁻¹ :=
  congrArg Inv.inv P.anticanonical

/-- A cycle pair is *root-free* when it has no internal `(-2)`-curves (prime divisors disjoint
from the boundary of self-intersection `-2`). -/
def IsRootFree : Prop :=
  ∀ r : CodimensionOnePoint P.surface,
    Disjoint (closure {(r : P.surface)}) P.boundaryIdeal.support →
    Chow.classIntersectionNumber k P.surface (LineBundleClass.primeDivisorClass r)
      (LineBundleClass.primeDivisorClass r) ≠ -2

/-- Unfolding lemma for `IsRootFree`. -/
theorem isRootFree_def :
    P.IsRootFree ↔
      ∀ r : CodimensionOnePoint P.surface,
        Disjoint (closure {(r : P.surface)}) P.boundaryIdeal.support →
        Chow.classIntersectionNumber k P.surface (LineBundleClass.primeDivisorClass r)
          (LineBundleClass.primeDivisorClass r) ≠ -2 := Iff.rfl

@[simp]
theorem isRootFree_reverse : P.reverse.IsRootFree ↔ P.IsRootFree := Iff.rfl

@[simp]
theorem isRootFree_rotate (a : ZMod n) : (P.rotate a).IsRootFree ↔ P.IsRootFree := Iff.rfl

@[simp]
theorem isRootFree_reindex (g : DihedralGroup n) : (P.reindex g).IsRootFree ↔ P.IsRootFree :=
  Iff.rfl

/-- A cycle pair has a *nef square-zero boundary* when its anticanonical boundary class is nef
with self-intersection zero. -/
def IsNefSquareZero : Prop :=
  P.boundaryLineBundleClass.IsNef k (P.surface ↘ S) ∧
    Chow.classIntersectionNumber k P.surface P.boundaryLineBundleClass
      P.boundaryLineBundleClass = 0

/-- Unfolding lemma for `IsNefSquareZero`. -/
theorem isNefSquareZero_def :
    P.IsNefSquareZero ↔
      P.boundaryLineBundleClass.IsNef k (P.surface ↘ S) ∧
        Chow.classIntersectionNumber k P.surface P.boundaryLineBundleClass
          P.boundaryLineBundleClass = 0 := Iff.rfl

/-- The boundary line bundle class of a nef square-zero cycle pair is nef. -/
theorem IsNefSquareZero.isNef {P : CyclePair k n} (h : P.IsNefSquareZero) :
    P.boundaryLineBundleClass.IsNef k (P.surface ↘ S) :=
  h.1

/-- The boundary line bundle class of a nef square-zero cycle pair has self-intersection zero. -/
theorem IsNefSquareZero.self_intersection_eq_zero {P : CyclePair k n} (h : P.IsNefSquareZero) :
    Chow.classIntersectionNumber k P.surface P.boundaryLineBundleClass
      P.boundaryLineBundleClass = 0 :=
  h.2

@[simp]
theorem isNefSquareZero_reverse : P.reverse.IsNefSquareZero ↔ P.IsNefSquareZero := Iff.rfl

@[simp]
theorem isNefSquareZero_rotate (a : ZMod n) :
    (P.rotate a).IsNefSquareZero ↔ P.IsNefSquareZero := Iff.rfl

@[simp]
theorem isNefSquareZero_reindex (g : DihedralGroup n) :
    (P.reindex g).IsNefSquareZero ↔ P.IsNefSquareZero := Iff.rfl

end CyclePair

end QPainleve
