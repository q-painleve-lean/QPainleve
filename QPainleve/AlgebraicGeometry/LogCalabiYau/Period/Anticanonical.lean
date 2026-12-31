/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.CyclePair
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Period.Restriction
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Period.Subdivision
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Torelli.Action
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Genus
public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical

import QPainleve.AlgebraicGeometry.AffineSpace.Dimension
import QPainleve.AlgebraicGeometry.Curves.Node.InternalCurve
import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Induction

/-!
# Period of a numbered anticanonical cycle

On a smooth projective rational surface a toric presentation supplies genus zero
for every normalized component. Only the numbering enters the resulting character.
Reversing the numbering inverts it.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.anticanonicalBoundaryPeriod`:
  oriented period character of a numbered anticanonical cycle.
* `QPainleve.CyclePair.period`: the oriented period character of a `CyclePair` (Looijenga pair).
* `QPainleve.CyclePair.isRootFree_of_period_ne_one`,
  `QPainleve.CyclePair.isRootFree_of_span_neg_two`,
  `QPainleve.CyclePair.period_eq_or_eq_inv_of_pairIso_of_cyclic`, and
  `QPainleve.CyclePair.isEmpty_pairIso_of_period_ne_of_cyclic`: root-freeness and
  pair-isomorphism obstruction criteria from the period character.
-/

public section

open AlgebraicGeometry CategoryTheory QPainleve
open TauCeti.AlgebraicGeometry TauCeti.Toric LineBundleClass

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [NeZero (2 : k₀)]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "g(" X ")" => (X ↘ S)
local notation "K(" X ")" => LineBundleClass.mk (Scheme.canonicalBundle k₀ X 2)

variable {X : Scheme} [X.Over (Spec (.of k₀))] [X.IsProjectiveOver k₀]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k₀))]
  [Scheme.IsRationalOver (X ↘ Spec (.of k₀))]
  {D : X.IdealSheafData} [PrestableFamily (D.subscheme ↘ Spec (.of k₀))]
  {n : ℕ} [NeZero n] {ι : Type} {p : ι → (D.subscheme ↘ Spec (.of k₀)).smoothLocus}
  (hD : D.IsEffectiveCartier) (A : Scheme.NodalCycleNumbering p n)

include A in
/-- Every normalized component of a numbered anticanonical cycle on a smooth
projective rational surface has genus zero. -/
theorem IsEffectiveCartier.genus_blowupComponent_eq_zero_of_anticanonical
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X))
    (v : irreducibleComponents (D.subscheme.singularLocus k₀).blowup) :
    (D.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0 := by
  let : Smooth g(X) := SmoothOfRelativeDimension.smooth 2 _
  let : IsIntegral X := (inferInstance : Scheme.IsRationalOver g(X)).isIntegral_of_smooth
  have hpres := D.hasToricPresentation_of_anticanonical_cycle k₀ (Pi.basisFun ℤ (Fin 2))
    (isIntegralLattice_intCast 2) A hD hK
  exact hpres.genus_blowupComponent_eq_zero hD v

variable [IsIntegral X]

/-- The oriented period of a numbered anticanonical cycle on a smooth projective
rational surface. The numbering fixes the order of the branches. -/
noncomputable def IsEffectiveCartier.anticanonicalBoundaryPeriod
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X)) :
    Multiplicative (D.boundaryOrthogonal k₀) →* k₀ˣ :=
  hD.boundaryPeriod (hD.genus_blowupComponent_eq_zero_of_anticanonical A hK) A

/-- The anticanonical character agrees with the general boundary period for any
proof of genus zero of the normalized components. -/
theorem IsEffectiveCartier.anticanonicalBoundaryPeriod_eq_boundaryPeriod
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X))
    (gD : ∀ v : irreducibleComponents (D.subscheme.singularLocus k₀).blowup,
      (D.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0) :
    hD.anticanonicalBoundaryPeriod A hK = hD.boundaryPeriod gD A :=
  (rfl)

/-- Reindexing the boundary cycle acts on the anticanonical period by the orientation sign. -/
@[simp] theorem IsEffectiveCartier.anticanonicalBoundaryPeriod_reindex
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X)) (g : DihedralGroup n)
    (x : Multiplicative (D.boundaryOrthogonal k₀)) :
    hD.anticanonicalBoundaryPeriod (A.reindex g) hK x =
      hD.anticanonicalBoundaryPeriod A hK x ^ (DihedralGroup.cycleOrientationSign g : ℤ) :=
  DFunLike.congr_fun
    (hD.boundaryPeriod_reindex (hD.genus_blowupComponent_eq_zero_of_anticanonical A hK) A g) x

/-- Changing the initial component of a numbered boundary preserves the period. -/
@[simp] theorem IsEffectiveCartier.anticanonicalBoundaryPeriod_rotate
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X)) (a : ZMod n)
    (x : Multiplicative (D.boundaryOrthogonal k₀)) :
    hD.anticanonicalBoundaryPeriod (A.rotate a) hK x = hD.anticanonicalBoundaryPeriod A hK x :=
  DFunLike.congr_fun
    (hD.boundaryPeriod_rotate (hD.genus_blowupComponent_eq_zero_of_anticanonical A hK) A a) x

/-- Reversing the branch order inverts the period. -/
@[simp] theorem IsEffectiveCartier.anticanonicalBoundaryPeriod_reverse
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X))
    (x : Multiplicative (D.boundaryOrthogonal k₀)) :
    hD.anticanonicalBoundaryPeriod A.reverse hK x = (hD.anticanonicalBoundaryPeriod A hK x)⁻¹ :=
  DFunLike.congr_fun
    (hD.boundaryPeriod_reverse (hD.genus_blowupComponent_eq_zero_of_anticanonical A hK) A) x

/-- The period is trivial precisely for classes restricting trivially to the boundary. -/
@[simp] theorem IsEffectiveCartier.anticanonicalBoundaryPeriod_eq_one_iff
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X))
    (x : Multiplicative (D.boundaryOrthogonal k₀)) :
    hD.anticanonicalBoundaryPeriod A hK x = 1 ↔ pullback D.subschemeι x.toAdd.val.toMul = 1 :=
  hD.boundaryPeriod_eq_one_iff (hD.genus_blowupComponent_eq_zero_of_anticanonical A hK) A x

end AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve.CyclePair

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [NeZero (2 : k₀)]
  {n : ℕ} [NeZero n] (P : CyclePair k₀ n)

/-- Every normalized component of the boundary of a cycle pair has genus zero. -/
theorem genus_blowupComponent_eq_zero
    (v : irreducibleComponents (P.boundary.singularLocus k₀).blowup) :
    (P.boundary.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0 :=
  P.isEffectiveCartier_boundaryIdeal.genus_blowupComponent_eq_zero_of_anticanonical
    P.cycle P.anticanonical v

/-- The oriented period character `φ_P : D^⊥ → kˣ` of a log Calabi–Yau cycle pair. -/
noncomputable def period :
    Multiplicative P.boundaryOrthogonal →* k₀ˣ :=
  P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod P.cycle P.anticanonical

/-- Unfolding lemma for `CyclePair.period`. -/
theorem period_def :
    P.period =
      P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod P.cycle P.anticanonical :=
  (rfl)

/-- The period character agrees with the general boundary period for any proof of genus zero. -/
theorem period_eq_boundaryPeriod
    (gP : ∀ v : irreducibleComponents (P.boundary.singularLocus k₀).blowup,
      (P.boundary.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0) :
    P.period = P.isEffectiveCartier_boundaryIdeal.boundaryPeriod gP P.cycle :=
  (rfl)

/-- Rotating the starting component of a cycle pair preserves its period character. -/
@[simp]
theorem period_rotate (a : ZMod n) (x : Multiplicative P.boundaryOrthogonal) :
    (P.rotate a).period x = P.period x :=
  P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_rotate P.cycle P.anticanonical a x

/-- Reindexing a cycle pair by a dihedral symmetry acts on its period by the orientation sign. -/
@[simp]
theorem period_reindex (g : DihedralGroup n) (x : Multiplicative P.boundaryOrthogonal) :
    (P.reindex g).period x = P.period x ^ (DihedralGroup.cycleOrientationSign g : ℤ) :=
  P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_reindex P.cycle P.anticanonical g x

/-- Reversing the orientation of a cycle pair inverts its period character. -/
@[simp]
theorem period_reverse (x : Multiplicative P.boundaryOrthogonal) :
    P.reverse.period x = (P.period x)⁻¹ :=
  P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_reverse P.cycle P.anticanonical x

/-- The period of a class is trivial precisely when its restriction to the boundary is trivial. -/
@[simp]
theorem period_eq_one_iff (x : Multiplicative P.boundaryOrthogonal) :
    P.period x = 1 ↔ pullback P.boundaryι x.toAdd.val.toMul = 1 :=
  P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_eq_one_iff
    P.cycle P.anticanonical x

/-- Naturality of the period character under a pair isomorphism: pulling back a boundary-orthogonal
class multiplies the exponent of the period by the orientation sign of the induced dihedral action
on the boundary cycle. -/
theorem period_pullback {Q : CyclePair k₀ n} (e : P.pair ≅ Q.pair)
    {x : Q.boundaryOrthogonal} {y : P.boundaryOrthogonal}
    (hxy : y.val.toMul = pullback (SurfacePair.surfaceIso e).hom x.val.toMul) :
    P.period (Multiplicative.ofAdd y) =
      Q.period (Multiplicative.ofAdd x) ^
        (DihedralGroup.cycleOrientationSign
          ((SurfacePair.boundaryIso e).boundaryCycleAction P.cycle Q.cycle) : ℤ) := by
  have h := P.isEffectiveCartier_boundaryIdeal.boundaryPeriod_pullback
    P.genus_blowupComponent_eq_zero P.cycle Q.isEffectiveCartier_boundaryIdeal
    Q.genus_blowupComponent_eq_zero Q.cycle (SurfacePair.surfaceIso e).hom
    (SurfacePair.boundaryIso e) (SurfacePair.boundaryIso_hom_comp e).symm x
  have hy : P.isEffectiveCartier_boundaryIdeal.boundaryOrthogonalPullback
      P.genus_blowupComponent_eq_zero Q.isEffectiveCartier_boundaryIdeal
      Q.genus_blowupComponent_eq_zero (SurfacePair.surfaceIso e).hom
      (SurfacePair.boundaryIso_hom_comp e).symm
      ((SurfacePair.boundaryIso e).singularLocusBlowupCommSq (R := k₀)) x = y := by
    apply Subtype.ext
    rw [← ofMul_toMul (Subtype.val _), ← ofMul_toMul y.val,
      Scheme.IdealSheafData.IsEffectiveCartier.coe_boundaryOrthogonalPullback, hxy]
  rw [hy] at h
  rw [P.period_def, Q.period_def,
    P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_eq_boundaryPeriod
      P.cycle P.anticanonical P.genus_blowupComponent_eq_zero,
    Q.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_eq_boundaryPeriod
      Q.cycle Q.anticanonical Q.genus_blowupComponent_eq_zero]
  exact h

/-- Naturality of the period character under a pair isomorphism, stated directly using the
canonical pullback isometry `NumberedSurfacePair.pairIsoBoundaryOrthogonalIsometry`. -/
theorem period_pairIsoBoundaryOrthogonalIsometry {Q : CyclePair k₀ n} (e : P.pair ≅ Q.pair)
    (x : Q.boundaryOrthogonal) :
    P.period (Multiplicative.ofAdd
        (P.toNumberedSurfacePair.pairIsoBoundaryOrthogonalIsometry Q.toNumberedSurfacePair e x)) =
      Q.period (Multiplicative.ofAdd x) ^
        (DihedralGroup.cycleOrientationSign
          ((SurfacePair.boundaryIso e).boundaryCycleAction P.cycle Q.cycle) : ℤ) :=
  P.period_pullback e (by simp)

/-- Functoriality of the period character as a group homomorphism under a pair isomorphism:
precomposing `P.period` with `pairIsoBoundaryOrthogonalIsometry` raises `Q.period` to the
orientation sign of the induced dihedral action. -/
theorem period_comp_pairIsoBoundaryOrthogonalIsometry {Q : CyclePair k₀ n} (e : P.pair ≅ Q.pair) :
    P.period.comp
        (P.toNumberedSurfacePair.pairIsoBoundaryOrthogonalIsometry
          Q.toNumberedSurfacePair e).toLinearEquiv.toAddEquiv.toMultiplicative.toMonoidHom =
      Q.period ^
        (DihedralGroup.cycleOrientationSign
          ((SurfacePair.boundaryIso e).boundaryCycleAction P.cycle Q.cycle) : ℤ) := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, pow_apply]
  have h := P.period_pairIsoBoundaryOrthogonalIsometry e x.toAdd
  rwa [ofAdd_toAdd] at h

/-- A morphism of cycle pairs inducing an oriented subdivision of their boundary cycles pulls back
boundary-orthogonal Picard classes and preserves their periods. -/
theorem period_pullback_of_subdivision {m : ℕ} [NeZero m] {Q : CyclePair k₀ m}
    (f : P.surface ⟶ Q.surface) {g : P.boundary ⟶ Q.boundary} [g.IsOver (Spec (.of k₀))]
    (hcomm : P.boundaryι ≫ f = g ≫ Q.boundaryι)
    (h : g.IsOrientedCycleSubdivision P.cycle Q.cycle)
    (a : Multiplicative Q.boundaryOrthogonal) :
    let b := Additive.ofMul (pullback f a.toAdd.val.toMul)
    ∃ hb : b ∈ P.boundaryOrthogonal,
      P.period (Multiplicative.ofAdd ⟨b, hb⟩) = Q.period a :=
  P.isEffectiveCartier_boundaryIdeal.boundaryPeriod_pullback_of_subdivision
    Q.isEffectiveCartier_boundaryIdeal P.genus_blowupComponent_eq_zero
    Q.genus_blowupComponent_eq_zero f hcomm h a

/-- Any prime curve disjoint from the boundary of a cycle pair defines a class in `D^⊥` with
trivial period (`φ([B]) = 1`). In particular, every internal `(-2)`-curve lies in `ker φ`. -/
theorem period_eq_one_of_disjoint (q : CodimensionOnePoint P.surface)
    (hq : Disjoint (closure {(q : P.surface)}) (P.boundaryIdeal.support : Set P.surface)) :
    ∃ hqK : Additive.ofMul (primeDivisorClass q) ∈ P.boundaryOrthogonal,
      P.period (Multiplicative.ofAdd ⟨_, hqK⟩) = 1 := by
  obtain ⟨hqK, hres⟩ :=
    P.isEffectiveCartier_boundaryIdeal.restrictBoundaryOrthogonal_eq_one_of_disjoint_primeDivisor
      P.genus_blowupComponent_eq_zero q hq
  refine ⟨hqK, ?_⟩
  rw [P.period_def,
    P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_eq_boundaryPeriod
      P.cycle P.anticanonical P.genus_blowupComponent_eq_zero,
    Scheme.IdealSheafData.IsEffectiveCartier.boundaryPeriod_apply, hres, map_one]

/-- If the period character avoids `1` on every class of square `-2` in `D^⊥`, then the cycle pair
is root-free (contains no internal `(-2)`-curves). -/
theorem isRootFree_of_period_ne_one
    (hroot : ∀ x : P.boundaryOrthogonal,
      Chow.intersectionBilinForm k₀ P.surface x.val x.val = -2 →
        P.period (Multiplicative.ofAdd x) ≠ 1) : P.IsRootFree := by
  rw [P.isRootFree_def]
  intro q hq hsq
  obtain ⟨hqK, hper⟩ := P.period_eq_one_of_disjoint q hq
  exact hroot ⟨_, hqK⟩
    (by simpa only [Chow.intersectionBilinForm_apply, toMul_ofMul] using hsq) hper

/-- If the period character of a cycle pair is injective, the boundary meets every prime curve. -/
theorem not_disjoint_boundary_of_period_injective (hinj : Function.Injective P.period)
    (q : CodimensionOnePoint P.surface) :
    ¬ Disjoint (closure {(q : P.surface)}) (P.boundaryIdeal.support : Set P.surface) := by
  have hres : Function.Injective
      (P.isEffectiveCartier_boundaryIdeal.restrictBoundaryOrthogonal
        P.genus_blowupComponent_eq_zero) := by
    rw [← P.isEffectiveCartier_boundaryIdeal.boundaryPeriod_injective_iff
        P.genus_blowupComponent_eq_zero P.cycle,
      ← P.isEffectiveCartier_boundaryIdeal.anticanonicalBoundaryPeriod_eq_boundaryPeriod
        P.cycle P.anticanonical P.genus_blowupComponent_eq_zero]
    exact hinj
  exact P.isEffectiveCartier_boundaryIdeal
    |>.not_disjoint_primeDivisor_of_restrictBoundaryOrthogonal_injective
      P.genus_blowupComponent_eq_zero hres q

/-- Any cycle pair with injective period character is root-free. -/
theorem isRootFree_of_period_injective (hinj : Function.Injective P.period) : P.IsRootFree :=
  P.isRootFree_def.mpr fun q hq ↦ (P.not_disjoint_boundary_of_period_injective hinj q hq).elim

/-- When the boundary orthogonal complement `D^⊥` is trivial, the period character is constantly
`1`. -/
@[simp]
theorem period_eq_one_of_boundaryOrthogonal_eq_bot (hbot : P.boundaryOrthogonal = ⊥)
    (x : Multiplicative P.boundaryOrthogonal) : P.period x = 1 := by
  have hx : x = 1 := Multiplicative.toAdd.injective (Subtype.ext (by
    simpa [hbot] using x.toAdd.property))
  rw [hx, map_one]

/-- When the boundary orthogonal complement `D^⊥` is trivial, the period character is vacuously
injective. -/
theorem period_injective_of_boundaryOrthogonal_eq_bot (hbot : P.boundaryOrthogonal = ⊥) :
    Function.Injective P.period := fun x y _ ↦
  Multiplicative.toAdd.injective (Subtype.ext (by
    have hx : x.toAdd.val = 0 := by simpa [hbot] using x.toAdd.property
    have hy : y.toAdd.val = 0 := by simpa [hbot] using y.toAdd.property
    exact hx.trans hy.symm))

/-- **Root-freeness from a single rank-one `(-2)`-generator.** If `D^⊥` is cyclic, generated by a
class `α` of square `-2` whose period is nontrivial (`φ(α) ≠ 1`), then `P` is root-free. -/
theorem isRootFree_of_span_neg_two {α : P.boundaryOrthogonal}
    (hgen : ∀ y : P.boundaryOrthogonal, ∃ m : ℤ, y = m • α)
    (hαsq : Chow.intersectionBilinForm k₀ P.surface α.val α.val = -2)
    (hper : P.period (Multiplicative.ofAdd α) ≠ 1) : P.IsRootFree := by
  refine P.isRootFree_of_period_ne_one fun y hy ↦ ?_
  obtain ⟨m, rfl⟩ := hgen y
  have hsq : m * m * (-2) = -2 := by
    rw [Submodule.coe_smul_of_tower, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hαsq] at hy
    simpa [smul_eq_mul, mul_assoc] using hy
  have hm : m = 1 ∨ m = -1 := mul_self_eq_one_iff.mp (by omega)
  rw [ofAdd_zsmul, map_zpow]
  rcases hm with rfl | rfl
  · simpa using hper
  · simpa using inv_ne_one.mpr hper

/-- **Period invariance up to inversion for cyclic non-isotropic `D^⊥`.** If `P` has cyclic
`D^⊥ = ℤ · α` with `α² ≠ 0` and `β ∈ Q.boundaryOrthogonal` has the same self-intersection
`β² = α²`, then any surface-pair isomorphism `P.pair ≅ Q.pair` forces `φ_P(α) = φ_Q(β)` or
`φ_P(α) = φ_Q(β)⁻¹`. -/
theorem period_eq_or_eq_inv_of_pairIso_of_cyclic {Q : CyclePair k₀ n}
    (e : P.pair ≅ Q.pair) {α : P.boundaryOrthogonal} {β : Q.boundaryOrthogonal}
    (hgen : ∀ y : P.boundaryOrthogonal, ∃ m : ℤ, y = m • α)
    (hαne : Chow.intersectionBilinForm k₀ P.surface α.val α.val ≠ 0)
    (hsq : Chow.intersectionBilinForm k₀ Q.surface β.val β.val =
      Chow.intersectionBilinForm k₀ P.surface α.val α.val) :
    P.period (Multiplicative.ofAdd α) = Q.period (Multiplicative.ofAdd β) ∨
      P.period (Multiplicative.ofAdd α) = (Q.period (Multiplicative.ofAdd β))⁻¹ := by
  let φ := P.toNumberedSurfacePair.pairIsoBoundaryOrthogonalIsometry Q.toNumberedSurfacePair e
  obtain ⟨m, hmEq⟩ := hgen (φ β)
  have hφsq : Chow.intersectionBilinForm k₀ P.surface (φ β).val (φ β).val =
      Chow.intersectionBilinForm k₀ P.surface α.val α.val :=
    (φ.map_app β β).trans hsq
  have hmul : (m * m) * Chow.intersectionBilinForm k₀ P.surface α.val α.val =
      1 * Chow.intersectionBilinForm k₀ P.surface α.val α.val := by
    rw [hmEq, Submodule.coe_smul_of_tower, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right] at hφsq
    simpa [smul_eq_mul, mul_assoc] using hφsq
  have hm : m = 1 ∨ m = -1 := mul_self_eq_one_iff.mp (mul_right_cancel₀ hαne hmul)
  have hper : P.period (Multiplicative.ofAdd (φ β)) =
      Q.period (Multiplicative.ofAdd β) ^
        (DihedralGroup.cycleOrientationSign
          ((SurfacePair.boundaryIso e).boundaryCycleAction P.cycle Q.cycle) : ℤ) :=
    P.period_pairIsoBoundaryOrthogonalIsometry e β
  rw [hmEq, ofAdd_zsmul, map_zpow] at hper
  rcases hm with rfl | rfl <;>
    rcases Int.units_eq_one_or (DihedralGroup.cycleOrientationSign
      ((SurfacePair.boundaryIso e).boundaryCycleAction P.cycle Q.cycle)) with hs | hs
  · left; simpa [hs] using hper
  · right; simpa [hs] using hper
  · right; simpa [hs] using congrArg Inv.inv hper
  · left; simpa [hs] using congrArg Inv.inv hper

/-- **Moduli distinction for cyclic non-isotropic `D^⊥`.** If `D^⊥ = ℤ · α` with `α² ≠ 0` on `P`
and `β ∈ Q.boundaryOrthogonal` has `β² = α²` with periods neither equal nor mutually inverse, then
`P` and `Q` are not isomorphic as surface pairs. -/
theorem isEmpty_pairIso_of_period_ne_of_cyclic {Q : CyclePair k₀ n}
    {α : P.boundaryOrthogonal} {β : Q.boundaryOrthogonal}
    (hgen : ∀ y : P.boundaryOrthogonal, ∃ m : ℤ, y = m • α)
    (hαne : Chow.intersectionBilinForm k₀ P.surface α.val α.val ≠ 0)
    (hsq : Chow.intersectionBilinForm k₀ Q.surface β.val β.val =
      Chow.intersectionBilinForm k₀ P.surface α.val α.val)
    (hne : P.period (Multiplicative.ofAdd α) ≠ Q.period (Multiplicative.ofAdd β) ∧
      P.period (Multiplicative.ofAdd α) ≠ (Q.period (Multiplicative.ofAdd β))⁻¹) :
    IsEmpty (P.pair ≅ Q.pair) :=
  ⟨fun e ↦ (P.period_eq_or_eq_inv_of_pairIso_of_cyclic e hgen hαne hsq).elim hne.1 hne.2⟩

end QPainleve.CyclePair
