/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.CartierDivisor.Support
public import QPainleve.AlgebraicGeometry.Chow.Nef.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.IdealSheaf

/-!
# Multiplicities of connected nef divisors of square zero

On a locally factorial projective surface, the prime components of a connected
effective nef divisor of square zero have a one-dimensional space of numerical
relations for their intersection matrix. The coefficient vector spans the kernel.
In particular, two nef effective Cartier divisors of square zero with the same
connected support and each having a component of multiplicity one agree as divisors.

The connectedness argument follows Tau Ceti's
`Scheme.Hom.specialFiberIntersectionMatrix_reflTransGen`. The linear algebra is
Tau Ceti's
`Matrix.dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero`, which formalizes
[Stacks Project, Lemma 55.2.3](https://stacks.math.columbia.edu/tag/0C5X).
-/

public section

open AlgebraicGeometry TopologicalSpace Matrix
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

local notation "cl" => Scheme.CartierDivisor.weilToLineBundleClassHom X
local notation "primeClass" => (LineBundleClass.primeDivisorClass (X := X))

variable [X.IsProjectiveOver k]

private theorem intersection_mulVec_eq_zero (hX : topologicalKrullDim X = 2)
    (D E : SchemeWeilDivisor X) (hED : E.support ⊆ D.support)
    (hE : ∀ p ∈ D.support, classIntersectionNumber k X (cl E).toMul (primeClass p) = 0) :
    primeIntersectionMatrix k (Subtype.val : D.support → CodimensionOnePoint X) *ᵥ
      (fun p : D.support ↦ E p) = 0 := by
  funext p
  have hp := hE p p.property
  rw [classIntersectionNumber_comm, classIntersectionNumber_weilToLineBundleClassHom_right k hX.le,
    Finsupp.sum, Finset.sum_subset hED (fun q _ hq ↦ by simp [Finsupp.notMem_support_iff.mp hq]),
    ← Finset.sum_coe_sort] at hp
  simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, primeIntersectionMatrix_apply, mul_comm]
    using hp

omit [X.IsProjectiveOver k] [X.Over (Spec (.of k))] in
private theorem biUnion_closure_eq_support_idealSheaf {D : SchemeWeilDivisor X} (hD : 0 ≤ D) :
    ⋃ η ∈ D.support, closure {(η : X)} = ((D.idealSheaf hD).support : Set X) := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe,
    SchemeWeilDivisor.mem_support_idealSheaf_iff hD, specializes_iff_mem_closure]

private theorem mul_eq_mul_of_intersection_mulVec_eq_zero
    (hX : topologicalKrullDim X = 2) {D : SchemeWeilDivisor X}
    (hD : 0 ≤ D) (hconnected : IsPreconnected ((D.idealSheaf hD).support : Set X))
    (hnef : LineBundleClass.IsNef k (X ↘ Spec (.of k)) (cl D).toMul)
    (hzero : classIntersectionNumber k X (cl D).toMul (cl D).toMul = 0)
    {w : D.support → ℤ}
    (hw : primeIntersectionMatrix k (Subtype.val : D.support → CodimensionOnePoint X) *ᵥ w = 0) :
    ∀ p q : D.support, D q * w p = D p * w q := by
  exact (primeIntersectionMatrix_mulVec_eq_zero_iff k hX.le hD
    ((weilToLineBundleClassHom_mem_orthogonal_boundaryLattice_iff_of_isNef k hX hD hnef).mpr hzero)
    ((biUnion_closure_eq_support_idealSheaf hD).symm ▸ hconnected) w).mp hw

/-- Let `D` be a nef effective divisor of square zero with preconnected support.
Any Weil divisor `E` supported on `D` that is orthogonal to its prime components
has coefficient vector proportional to that of `D`. The cross-product identity
expresses proportionality over the integers. -/
theorem mul_coeff_eq_mul_coeff_of_orthogonal_of_nef_square_zero
    (hX : topologicalKrullDim X = 2) {D E : SchemeWeilDivisor X}
    (hD : 0 ≤ D) (hconnected : IsPreconnected ((D.idealSheaf hD).support : Set X))
    (hnef : LineBundleClass.IsNef k (X ↘ Spec (.of k)) (cl D).toMul)
    (hzero : classIntersectionNumber k X (cl D).toMul (cl D).toMul = 0)
    (hED : E.support ⊆ D.support)
    (hE : ∀ p ∈ D.support, classIntersectionNumber k X (cl E).toMul (primeClass p) = 0)
    (p q : CodimensionOnePoint X) :
    D p * E q = E p * D q := by
  by_cases hp : p ∈ D.support
  case neg =>
    have hpE : p ∉ E.support := fun h ↦ hp (hED h)
    simp [Finsupp.notMem_support_iff.mp hp, Finsupp.notMem_support_iff.mp hpE]
  by_cases hq : q ∈ D.support
  case neg =>
    have hqE : q ∉ E.support := fun h ↦ hq (hED h)
    simp [Finsupp.notMem_support_iff.mp hq, Finsupp.notMem_support_iff.mp hqE]
  have hpair := mul_eq_mul_of_intersection_mulVec_eq_zero k hX hD hconnected hnef hzero
    (intersection_mulVec_eq_zero k hX D E hED hE) ⟨q, hq⟩ ⟨p, hp⟩
  simpa only [mul_comm (D q) (E p)] using hpair

/-- In any numbering of the prime components of a connected effective nef divisor
of square zero, its coefficient vector generates the full integral kernel of the
intersection matrix when some component has multiplicity one. -/
theorem ker_primeIntersectionMatrix_eq_span_of_nef_square_zero
    (hX : topologicalKrullDim X = 2) {D : SchemeWeilDivisor X}
    (hD : 0 ≤ D) (hconnected : IsPreconnected ((D.idealSheaf hD).support : Set X))
    (hnef : LineBundleClass.IsNef k (X ↘ Spec (.of k)) (cl D).toMul)
    (hzero : classIntersectionNumber k X (cl D).toMul (cl D).toMul = 0)
    {ι : Type*} [Fintype ι] (e : ι ≃ D.support) (p : D.support) (hp : D p = 1) :
    (primeIntersectionMatrix k (Subtype.val ∘ e)).mulVecLin.ker =
      Submodule.span ℤ {fun i ↦ D (e i)} := by
  let B := primeIntersectionMatrix k (Subtype.val : D.support → CodimensionOnePoint X)
  have hB : primeIntersectionMatrix k (Subtype.val ∘ e) = B.submatrix e e := by
    ext i j
    simp [B]
  have hmul (w : ι → ℤ) :
      (primeIntersectionMatrix k (Subtype.val ∘ e)) *ᵥ w = 0 ↔ (B *ᵥ (w ∘ e.symm)) = 0 := by
    rw [hB, Matrix.submatrix_mulVec_equiv]
    exact ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (e.symm i),
      fun h ↦ by rw [h]; rfl⟩
  ext w
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmul, Submodule.mem_span_singleton]
  constructor
  · intro hw
    refine ⟨w (e.symm p), funext fun i ↦ ?_⟩
    have hpair := mul_eq_mul_of_intersection_mulVec_eq_zero k hX hD hconnected hnef hzero hw
      p (e i)
    simpa only [hp, one_mul, Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm (D (e i))] using hpair
  · rintro ⟨a, rfl⟩
    have hv : (a • (fun i ↦ D (e i))) ∘ e.symm = a • (fun i : D.support ↦ D i) := by
      funext i
      simp
    rw [hv, mulVec_smul, intersection_mulVec_eq_zero k hX D D subset_rfl
      ((classIntersectionNumber_weilToLineBundleClassHom_self_eq_zero_iff k hX hD hnef).mp hzero),
      smul_zero]

/-- Two effective nef Weil divisors of square zero with the same preconnected support
are equal if each has a prime component of multiplicity one. The two components
used to normalize the coefficient vectors can be different. -/
theorem eq_of_nef_square_zero_boundary_multiplicities
    (hX : topologicalKrullDim X = 2) {D E : SchemeWeilDivisor X}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hsupport : D.support = E.support)
    (hconnected : IsPreconnected ((D.idealSheaf hD).support : Set X))
    (hnefD : LineBundleClass.IsNef k (X ↘ Spec (.of k)) (cl D).toMul)
    (hnefE : LineBundleClass.IsNef k (X ↘ Spec (.of k)) (cl E).toMul)
    (hzeroD : classIntersectionNumber k X (cl D).toMul (cl D).toMul = 0)
    (hzeroE : classIntersectionNumber k X (cl E).toMul (cl E).toMul = 0)
    {p q : CodimensionOnePoint X} (hp : D p = 1) (hq : E q = 1) : D = E := by
  have hpair := mul_coeff_eq_mul_coeff_of_orthogonal_of_nef_square_zero k hX hD
    hconnected hnefD hzeroD hsupport.ge
    (hsupport ▸ (classIntersectionNumber_weilToLineBundleClassHom_self_eq_zero_iff
      k hX hE hnefE).mp hzeroE)
  have hprod : E p * D q = 1 := by simpa [hp, hq] using (hpair p q).symm
  have hp' : E p = 1 := Int.eq_one_of_mul_eq_one_right (hE p) hprod
  apply Finsupp.ext
  intro r
  simpa [hp, hp'] using (hpair p r).symm

open Scheme.IdealSheafData in
/-- On a locally factorial projective surface, the scheme structures of two effective Cartier
divisors with the same preconnected support are equal if both are nef of square zero and
each has multiplicity one at some prime component. -/
theorem eq_of_nef_square_zero_of_support_eq
    (hX : topologicalKrullDim X = 2) {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hsupport : I.support = J.support) (hconnected : IsPreconnected (I.support : Set X))
    (hnefI : LineBundleClass.IsNef k (X ↘ Spec (.of k))
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹)
    (hnefJ : LineBundleClass.IsNef k (X ↘ Spec (.of k))
      (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹)
    (hzeroI : classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 0)
    (hzeroJ : classIntersectionNumber k X (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ = 0)
    {p q : CodimensionOnePoint X}
    (hp : hI.toCartierDivisor.toWeilDivisor p = 1)
    (hq : hJ.toCartierDivisor.toWeilDivisor q = 1) : I = J := by
  have : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  let D := hI.toCartierDivisor.toWeilDivisor
  let E := hJ.toCartierDivisor.toWeilDivisor
  have hD := (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg _).mp
    hI.isEffective_toCartierDivisor
  have hE := (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg _).mp
    hJ.isEffective_toCartierDivisor
  have hID : D.idealSheaf hD = I :=
    (SchemeWeilDivisor.idealSheaf_toWeilDivisor hI.isEffective_toCartierDivisor).trans
      hI.idealSheaf_toCartierDivisor
  have hsupp : D.support = E.support := by
    ext r
    have h := (hI.coeff_toWeilDivisor_eq_zero_iff r).trans
      ((hsupport.symm ▸ hJ.coeff_toWeilDivisor_eq_zero_iff r :
        WeilDivisor.coeff E r = 0 ↔ (r : X) ∉ I.support)).symm
    simpa only [Finsupp.mem_support_iff, WeilDivisor.coeff] using not_congr h
  have hclI : (cl D).toMul = (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
    rw [Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor, toMul_ofMul,
      hI.toLineBundleClass_toCartierDivisor]
  have hclJ : (cl E).toMul = (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ := by
    rw [Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor, toMul_ofMul,
      hJ.toLineBundleClass_toCartierDivisor]
  have heq := eq_of_nef_square_zero_boundary_multiplicities k hX hD hE hsupp
    (hID.symm ▸ hconnected) (hclI.symm ▸ hnefI) (hclJ.symm ▸ hnefJ)
    (by rwa [hclI]) (by rwa [hclJ]) hp hq
  apply (hI.toCartierDivisor_eq_iff hJ).mp
  apply Scheme.CartierDivisor.toWeilDivisorHom_injective
  simpa only [Scheme.CartierDivisor.toWeilDivisorHom_apply] using heq

end TauCeti.AlgebraicGeometry.Chow
