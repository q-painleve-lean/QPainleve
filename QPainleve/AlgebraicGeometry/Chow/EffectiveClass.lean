/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Effective
public import Mathlib.Algebra.Group.Irreducible.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import QPainleve.AlgebraicGeometry.Chow.Ample
public import QPainleve.AlgebraicGeometry.LineBundle.EffectiveClass

/-!
# Effective classes and prime curves

On a locally factorial projective surface, intersection with an effective class
is governed by the degrees of its prime components. A nonzero effective class
of nonpositive degree admits a prime component of nonpositive degree, and its
complement is effective.

An effective divisor meeting a prime curve negatively contains the curve. When the
divisor has the class of the curve itself, subtracting that component leaves an
effective divisor of class zero, which vanishes by intersection with an ample class.
Consequently the classes of negative prime curves are exactly the additive
irreducibles of negative square in the monoid of effective classes. This criterion
lets an isometry preserving effective classes transport the negative prime curves.

See [Sakai, *Rational surfaces associated with affine root systems and geometry
of the Painlevé equations*, §4](https://doi.org/10.1007/s002200100446) for the
effective-class condition in the definition of a Cremona isometry.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

universe u

local notation "cl" => weilToLineBundleClassHom
local notation "P" => LineBundleClass.primeDivisorClass

namespace TauCeti.AlgebraicGeometry.Chow

open _root_.AlgebraicGeometry.Scheme

section LocallyFactorial

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsProjectiveOver k]

local notation "I(" Z ")" => classIntersectionNumber k Z
local notation "Pic" => Additive (LineBundleClass X)

omit [AlgebraicGeometry.IsNoetherian X] in
/-- A nef class has nonnegative intersection with any effective Picard class. -/
theorem intersection_nonneg_of_mem_effectiveClasses
    (hX : topologicalKrullDim X = 2) {h : LineBundleClass X} {a : Pic}
    (hh : h.IsNef k (X ↘ Spec (.of k))) (ha : a ∈ X.effectiveClasses) :
    0 ≤ I(X) h a.toMul := by
  obtain ⟨D, hD, rfl⟩ := mem_effectiveClasses.mp ha
  rw [toMul_ofMul, ← inv_inv D.toLineBundleClass, ← hD.mk_idealSheaf_eq_inv]
  exact classIntersectionNumber_nonneg_of_isNef_of_isEffectiveCartier k hX hh
    hD.isEffectiveCartier_idealSheaf

omit [AlgebraicGeometry.IsNoetherian X] in
/-- If a class has negative intersection with a nef class, repeatedly adding it to an
effective class yields an effective twist whose next twist is ineffective. -/
theorem exists_last_effective_add_nsmul
    (hX : topologicalKrullDim X = 2) {h : LineBundleClass X} {a b : Pic}
    (hnef : h.IsNef k (X ↘ Spec (.of k))) (hneg : I(X) h b.toMul < 0)
    (ha : a ∈ X.effectiveClasses) :
    ∃ n : ℕ, a + n • b ∈ X.effectiveClasses ∧ a + (n + 1) • b ∉ X.effectiveClasses := by
  have hlarge : ∃ n : ℕ, a + n • b ∉ X.effectiveClasses := by
    let n := (I(X) h a.toMul).toNat + 1
    refine ⟨n, fun he ↦ ?_⟩
    have hpos := intersection_nonneg_of_mem_effectiveClasses k hX hnef he
    rw [toMul_add, toMul_nsmul, classIntersectionNumber_mul_right k hX.le,
      classIntersectionNumber_pow_right k hX] at hpos
    have hm := mul_le_mul_of_nonneg_left (show I(X) h b.toMul ≤ -1 by omega)
      (Int.natCast_nonneg n)
    simp only [n, mul_neg, mul_one] at hpos hm
    omega
  simpa only [not_not] using
    Nat.exists_not_and_succ_of_not_zero_of_exists (by simpa using ha) hlarge

omit [AlgebraicGeometry.IsNoetherian X] in
/-- A nonzero effective Picard class has positive intersection with every ample class. -/
theorem classIntersectionForm_pos_of_isAmple_of_mem_effectiveClasses
    (hX : topologicalKrullDim X = 2) {H a : Additive (LineBundleClass X)} (hH : H.toMul.IsAmple)
    (ha : a ∈ X.effectiveClasses) (hne : a ≠ 0) : 0 < classIntersectionForm k hX.le H a := by
  rw [classIntersectionForm_apply, classIntersectionNumber_comm]
  exact classIntersectionNumber_pos_of_mem_effectiveClasses k hX ha hne hH

/-- A class with nonnegative intersection against all prime divisors has nonnegative
intersection against every effective Picard class. -/
theorem classIntersectionForm_nonneg_of_mem_effectiveClasses
    (hX : topologicalKrullDim X = 2) {a b : Additive (LineBundleClass X)}
    (hb : ∀ p : CodimensionOnePoint X, 0 ≤ classIntersectionForm k hX.le b (Additive.ofMul (P p)))
    (ha : a ∈ X.effectiveClasses) : 0 ≤ classIntersectionForm k hX.le b a := by
  obtain ⟨D, hD, rfl⟩ := mem_effectiveClasses_iff_exists_weilDivisor.mp ha
  rw [classIntersectionForm_apply, classIntersectionNumber_weilToLineBundleClassHom_right k hX.le]
  refine Finsupp.sum_nonneg fun p _ ↦ mul_nonneg (hD p) ?_
  simpa only [classIntersectionForm_apply, toMul_ofMul] using hb p

/-- A prime divisor with nonnegative self-intersection meets every effective class
nonnegatively. -/
theorem classIntersectionForm_prime_nonneg_of_self_nonneg
    (hX : topologicalKrullDim X = 2) {p : CodimensionOnePoint X}
    (hp : 0 ≤ classIntersectionForm k hX.le (Additive.ofMul (P p)) (Additive.ofMul (P p)))
    {a : Additive (LineBundleClass X)} (ha : a ∈ X.effectiveClasses) :
    0 ≤ classIntersectionForm k hX.le (Additive.ofMul (P p)) a := by
  refine classIntersectionForm_nonneg_of_mem_effectiveClasses k hX (fun q ↦ ?_) ha
  rcases eq_or_ne p q with rfl | hne
  · exact hp
  · simpa only [classIntersectionForm_apply, toMul_ofMul] using
      classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hX.le hne

/-- A nonzero effective class of nonpositive intersection degree against a given
class has a prime component of nonpositive degree. The component can be taken
of strictly negative degree when the effective class has strictly negative degree. -/
theorem exists_primeDivisorClass_sub_mem_effectiveClasses_of_intersection_nonpos
    (hX : topologicalKrullDim X = 2) {a b : Additive (LineBundleClass X)}
    (ha : a ∈ X.effectiveClasses) (ha₀ : a ≠ 0) (h : classIntersectionForm k hX.le b a ≤ 0) :
    ∃ p : CodimensionOnePoint X, a - Additive.ofMul (P p) ∈ X.effectiveClasses ∧
      classIntersectionForm k hX.le b (Additive.ofMul (P p)) ≤ 0 ∧
      (classIntersectionForm k hX.le b a < 0 →
        classIntersectionForm k hX.le b (Additive.ofMul (P p)) < 0) := by
  simp only [classIntersectionForm_apply, toMul_ofMul] at h ⊢
  rcases h.lt_or_eq with hneg | hzero
  · obtain ⟨p, hp, hlt⟩ :=
      exists_sub_ofMul_primeDivisorClass_mem_effectiveClasses_of_neg k hX ha hneg
    exact ⟨p, hp, hlt.le, fun _ ↦ hlt⟩
  · obtain ⟨p, hp, hle⟩ :=
      exists_sub_ofMul_primeDivisorClass_mem_effectiveClasses_of_nonpos k hX ha ha₀ h
    exact ⟨p, hp, hle, fun hneg ↦ (hneg.ne hzero).elim⟩

end LocallyFactorial

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k] [IsIntegral Y]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]

/-- An effective-class-preserving isometry of smooth projective surfaces transports
each negative prime curve to the unique target prime with its image class and square. -/
theorem existsUnique_primeDivisorClass_eq_of_intersectionBilinForm_isometry
    (e : (intersectionBilinForm k X).IsometryEquiv (intersectionBilinForm k Y))
    (he : X.effectiveClasses.map e.toLinearEquiv.toAddEquiv.toAddMonoidHom = Y.effectiveClasses)
    (p : CodimensionOnePoint X) :
    let : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    let : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
    let : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
      (X ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    let : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y) :=
      (Y ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    classIntersectionNumber k X (P p) (P p) < 0 →
    ∃! q : CodimensionOnePoint Y, Additive.ofMul (P q) = e (Additive.ofMul (P p)) ∧
      classIntersectionNumber k Y (P q) (P q) = classIntersectionNumber k X (P p) (P p) := by
  intro _ _ _ _ hp
  let f := X ↘ Spec (CommRingCat.of k)
  let g := Y ↘ Spec (CommRingCat.of k)
  have hX := topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := 2)
  have hY := topologicalKrullDim_eq_of_smoothOfRelativeDimension g (n := 2)
  let e' : (classIntersectionForm k hX.le).IsometryEquiv (classIntersectionForm k hY.le) :=
    { e.toLinearEquiv with
      map_app' := fun a b ↦ by
        simpa only [classIntersectionForm_apply, intersectionBilinForm_apply,
          LinearEquiv.toFun_eq_coe, LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv]
          using e.map_app b a }
  have he' (a : Additive (LineBundleClass X)) :
      e' a ∈ Y.effectiveClasses ↔ a ∈ X.effectiveClasses := by
    rw [← he]
    exact ⟨fun ⟨b, hb, h⟩ ↦ e.injective h ▸ hb, fun h ↦ ⟨a, h, rfl⟩⟩
  obtain ⟨q, hq, huniq⟩ :=
    existsUnique_ofMul_primeDivisorClass_eq_of_isometryEquiv k hX hY e' he' hp
  refine ⟨q, ⟨hq, ?_⟩, fun r hr ↦ huniq r hr.1⟩
  have h := e.map_app (Additive.ofMul (P p)) (Additive.ofMul (P p))
  rw [← show Additive.ofMul (P q) = e (Additive.ofMul (P p)) from hq] at h
  simpa only [intersectionBilinForm_apply, toMul_ofMul] using h

end TauCeti.AlgebraicGeometry.Chow
