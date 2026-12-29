/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import QPainleve.AlgebraicGeometry.Blowup.Canonical
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Projective
public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
import QPainleve.AlgebraicGeometry.Blowup.Tower.Canonical.Basic
import QPainleve.AlgebraicGeometry.Blowup.Tower.EulerCharacteristic
import QPainleve.AlgebraicGeometry.Modules.Differentials.Restriction
import QPainleve.AlgebraicGeometry.Chow.Isomorphism
import QPainleve.AlgebraicGeometry.Cohomology.Support
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-!
# The Picard pairing of a tower of point blowups

The Picard marking of a tower of point blowups identifies the intersection pairing with
the base pairing and one orthogonal summand of square `-1` per blowup. In the same marking
the canonical class has every exceptional coefficient equal to one. For two markings
of the same resolved class, this compares the canonical intersections on their bases.

The calculation uses the exceptional twist formula for a tower over a proper base.
Over an algebraically closed field the residue degrees in the general formula are all one.
For the one-point Picard and canonical class formulas, see
[Hacking, *Compact Complex Surfaces*, Propositions 7.1 and 7.2][Hacking].

[Hacking]: https://paulhacking.github.io/surfaces.pdf#page=34
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open LineBundleClass
open scoped BigOperators

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
variable [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

omit [SmoothOfRelativeDimension 2 f] in
/-- Intersection with a total exceptional class reads its negative coefficient
weighted by the residue degree of the centre. -/
theorem IsRegularPointTower.classIntersectionNumber_picardHom_exceptionalClass
    [IsProper f] (hT : IsRegularPointTower X T)
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (a : Additive (LineBundleClass X) × (Fin n → ℤ)) (i : Fin n) :
    Chow.classIntersectionNumber k Y (T.picardHom a).toMul (T.exceptionalClass i) =
      -(hT.centreResidueDegree k i : ℤ) * a.2 i := by
  have h₀ := hT.eulerCharBelow_sub_div_exceptionalClass k 0 i (N := 3) le_rfl
  have ha := hT.eulerCharBelow_sub_div_exceptionalClass k (-a) i (N := 3) le_rfl
  simp only [map_zero, toMul_zero, one_div, Prod.snd_zero, Pi.zero_apply, sub_zero, mul_one] at h₀
  simp only [map_neg, toMul_neg, div_eq_mul_inv, Prod.snd_neg, Pi.neg_apply] at ha
  rw [Chow.classIntersectionNumber_eq]
  linear_combination h₀ - ha

omit [SmoothOfRelativeDimension 2 f] in
/-- For rational centres, exceptional degrees recover the exceptional summand.
The minus sign comes from the square of a total exceptional divisor. -/
theorem IsRegularPointTower.eq_picardHom_of_mem_range_picardHom_comp_inr
    [IsProper f] (hT : IsRegularPointTower X T)
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (hd : ∀ j, hT.centreResidueDegree k j = 1)
    {y : Additive (LineBundleClass Y)} (hy : y ∈ LinearMap.range
      (T.picardHom.toIntLinearMap.comp
        (LinearMap.inr ℤ (Additive (LineBundleClass X)) (Fin n → ℤ)))) :
    y = T.picardHom (0, -(fun j ↦
      Chow.classIntersectionNumber k Y (T.exceptionalClass j) y.toMul)) := by
  obtain ⟨z, he⟩ := hy
  change T.picardHom (0, z) = y at he
  subst y
  congr 2
  funext j
  rw [Pi.neg_apply, Chow.classIntersectionNumber_comm]
  rw [hT.classIntersectionNumber_picardHom_exceptionalClass k, hd, Nat.cast_one, neg_mul,
    one_mul, neg_neg]

section EulerCharacteristic

variable [IsAlgClosed k]

/-- The change in twice the Euler characteristic in the Picard coordinates of a point-blowup
tower is the sum of the exceptional corrections `b * (1 - b)`. -/
theorem two_mul_eulerCharBelow_sub_picardHom [IsProper f] (hT : IsClosedPointTower X T)
    (a : Additive (LineBundleClass X) × (Fin n → ℤ)) :
    letI : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    2 * (eulerCharBelow k (T.picardHom a).toMul 3 - eulerCharBelow k a.1.toMul 3) =
      ∑ j, a.2 j * (1 - a.2 j) := by
  let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have h := hT.isRegularPointTower f
  simpa only [h.centreResidueDegree_eq_one_of_isAlgClosed k, Nat.cast_one, one_mul] using
    h.two_mul_eulerCharBelow_sub_picardHom k a (N := 3) le_rfl

variable [IsIntegral X] [X.IsProjectiveOver k]

/-- In the Picard marking the intersection pairing is the base pairing minus the dot product
of the exceptional coefficients. The exceptional generators are full pullbacks along all
later stages, so the formula includes towers with infinitely near centers. -/
theorem classIntersectionNumber_picardMarking (hT : IsClosedPointTower X T)
    (a b : Additive (LineBundleClass X) × (Fin n → ℤ)) :
    let : IsNoetherian X := isNoetherian_of_finiteType f
    letI : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    Chow.classIntersectionNumber k Y (T.picardMarking hT f a).toMul
      (T.picardMarking hT f b).toMul =
      Chow.classIntersectionNumber k X a.1.toMul b.1.toMul - ∑ j, a.2 j * b.2 j := by
  let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  have : IsNoetherian X := isNoetherian_of_finiteType f
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  dsimp only
  have hT' := hT.isRegularPointTower f
  rw [picardMarking_apply, picardMarking_apply, hT'.classIntersectionNumber_picardHom k]
  simp only [hT'.centreResidueDegree_eq_one_of_isAlgClosed k, Nat.cast_one, mul_one]

/-- The Picard marking of a closed-point tower is an isometry from the product
of the base intersection form and the negative dot product on exceptional coordinates. -/
noncomputable def IsClosedPointTower.picardMarkingIsometry (hT : IsClosedPointTower X T) :
    let : IsNoetherian X := isNoetherian_of_finiteType f
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    let : Y.IsProjectiveOver k := T.isProjectiveOver k (h := ⟨rfl⟩)
    let : IsIntegral Y := hT.isIntegral (f)
    let : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := hT.smoothOfRelativeDimension f
    ((Chow.intersectionBilinForm k X).prod
      (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin n → ℤ)))).IsometryEquiv
      (Chow.intersectionBilinForm k Y) := by
  intro _ _ _ _ _
  refine { T.picardMarking hT f with map_app' := ?_ }
  intro a b
  simpa only [LinearEquiv.toFun_eq_coe, Chow.intersectionBilinForm_apply,
    LinearMap.BilinForm.prod_apply, LinearMap.neg_apply, dotProductBilin_apply_apply, dotProduct,
    sub_eq_add_neg] using classIntersectionNumber_picardMarking k hT a b

/-- The tower isometry sends the base class and the exceptional coefficients to
their image under the Picard homomorphism. -/
@[simp]
theorem IsClosedPointTower.picardMarkingIsometry_apply (hT : IsClosedPointTower X T)
    (a : Additive (LineBundleClass X) × (Fin n → ℤ)) :
    hT.picardMarkingIsometry k a = T.picardHom a := by
  let : IsNoetherian X := isNoetherian_of_finiteType f
  exact T.picardMarking_apply hT f a

variable {k} in
omit [IsIntegral X] [X.IsProjectiveOver k] in
/-- Intersecting a marked class with the total exceptional class of one blowup
reads the negative of that blowup's coefficient. -/
theorem classIntersectionNumber_picardHom_exceptionalClass [IsProper f]
    (hT : IsClosedPointTower X T)
    (a : Additive (LineBundleClass X) × (Fin n → ℤ)) (j : Fin n) :
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    Chow.classIntersectionNumber k Y (T.picardHom a).toMul (T.exceptionalClass j) =
      -a.2 j := by
  let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have h := hT.isRegularPointTower f
  simpa only [h.centreResidueDegree_eq_one_of_isAlgClosed k, Nat.cast_one, neg_mul, one_mul] using
    h.classIntersectionNumber_picardHom_exceptionalClass k a j

omit [IsIntegral X] [X.IsProjectiveOver k] in
/-- Recover any class in the exceptional summand from its exceptional degrees.
The minus sign comes from the square of a total exceptional divisor. -/
theorem IsClosedPointTower.eq_picardHom_of_mem_range_picardHom_comp_inr
    [IsProper f] (hT : IsClosedPointTower X T)
    {y : Additive (LineBundleClass Y)} (hy : y ∈ LinearMap.range
      (T.picardHom.toIntLinearMap.comp
        (LinearMap.inr ℤ (Additive (LineBundleClass X)) (Fin n → ℤ)))) :
    letI : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    y = T.picardHom (0, -(fun j ↦
      Chow.classIntersectionNumber k Y (T.exceptionalClass j) y.toMul)) := by
  let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have h := hT.isRegularPointTower f
  exact h.eq_picardHom_of_mem_range_picardHom_comp_inr k
    (h.centreResidueDegree_eq_one_of_isAlgClosed k) hy

omit [IsAlgClosed k] [IsIntegral X] in
/-- The pullback of two Picard classes along a closed-point blowup tower preserves their
surface intersection number. -/
theorem IsClosedPointTower.classIntersectionNumber_pullback (hT : IsClosedPointTower X T)
    (a b : LineBundleClass X) :
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    Chow.classIntersectionNumber k Y (pullback T.toBase a) (pullback T.toBase b) =
      Chow.classIntersectionNumber k X a b := by
  let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsNoetherian X := isNoetherian_of_finiteType f
  exact (hT.isRegularPointTower f).classIntersectionNumber_pullback_toBase k a b

end EulerCharacteristic

section CanonicalClass

variable [PerfectField k]

/-- In an ordered point-blowup marking the canonical class has the base canonical class
as its first coordinate and coefficient one at each total-transform exceptional divisor. -/
theorem picardMarking_canonicalClass [IsIntegral X] [IsNoetherian X]
    (hT : IsClosedPointTower X T) :
    letI : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    letI : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) :=
      hT.smoothOfRelativeDimension f
    T.picardMarking hT f (Additive.ofMul (mk (Scheme.canonicalBundle k X 2)), fun _ ↦ 1) =
      Additive.ofMul (mk (Scheme.canonicalBundle k Y 2)) := by
  let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  let : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := hT.smoothOfRelativeDimension f
  exact (T.picardMarking_apply hT f _).trans
    (congrArg Additive.ofMul (hT.mk_canonicalBundle_picardHom k).symm)

/-- The canonical complement of a pulled-back line bundle has the base canonical
complement as its first coordinate and coefficient one at each exceptional divisor
in the total-transform marking. -/
theorem canonical_complement_picardHom [IsIntegral X] [IsNoetherian X]
    (hT : IsClosedPointTower X T) (L : InvertibleSheaf X) :
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    let : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := hT.smoothOfRelativeDimension f
    let M := (InvertibleSheaf.pullback T.toBase).obj L
    mk (InvertibleSheaf.tensorProduct (Scheme.canonicalBundle k Y 2) (InvertibleSheaf.dual M)) =
      (T.picardHom (Additive.ofMul (mk (InvertibleSheaf.tensorProduct (Scheme.canonicalBundle k X 2)
        (InvertibleSheaf.dual L))), fun _ ↦ 1)).toMul := by
  intro _ _ M
  have hK := congrArg Additive.toMul (picardMarking_canonicalClass k hT)
  rw [T.picardMarking_apply, toMul_ofMul] at hK
  have hM : mk M = (T.picardHom (Additive.ofMul (mk L), 0)).toMul := by
    rw [picardHom_apply_zero_right, toMul_ofMul, toMul_ofMul, pullback_mk]
  simp only [mk_tensorProduct, ← inv_mk]
  rw [← hK, hM, ← div_eq_mul_inv, ← toMul_sub, ← map_sub]
  simp only [Prod.mk_sub_mk, sub_zero]
  congr 2

end CanonicalClass

/-- Intersecting a marked class with the canonical class subtracts the sum of its
total exceptional coefficients from the canonical intersection on the base. -/
theorem IsClosedPointTower.classIntersectionNumber_picardHom_canonicalBundle
    [IsAlgClosed k] [IsIntegral X] [X.IsProjectiveOver k] (hT : IsClosedPointTower X T)
    (a : Additive (LineBundleClass X) × (Fin n → ℤ)) :
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    let : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) :=
      hT.smoothOfRelativeDimension f
    Chow.classIntersectionNumber k Y (T.picardHom a).toMul (mk (Scheme.canonicalBundle k Y 2)) =
      Chow.classIntersectionNumber k X a.1.toMul (mk (Scheme.canonicalBundle k X 2)) -
        ∑ j, a.2 j := by
  let : IsNoetherian X := isNoetherian_of_finiteType f
  have h := classIntersectionNumber_picardMarking k hT a
    (Additive.ofMul (mk (Scheme.canonicalBundle k X 2)), fun _ ↦ 1)
  dsimp only at h
  simpa only [picardMarking_canonicalClass, picardMarking_apply T hT f a,
    toMul_ofMul, mul_one] using h

/-- If two marked classes identify under an isomorphism of the resolved surfaces,
the change in anticanonical degree on their bases equals the change in the sum
of their orders. Each order is the negative of the total exceptional coefficient.
The two towers can have different lengths. -/
theorem IsClosedPointTower.classIntersectionNumber_canonicalBundle_sub_of_pullback_picardHom_eq
    [IsAlgClosed k] [IsIntegral X] [X.IsProjectiveOver k]
    {Z W : Scheme.{u}} {m : ℕ} {U : BlowupTower Z m W}
    [Z.Over (Spec (.of k))] [SmoothOfRelativeDimension 2 (Z ↘ Spec (.of k))]
    [IsIntegral Z] [Z.IsProjectiveOver k] (hT : IsClosedPointTower X T)
    (hU : IsClosedPointTower Z U) (e : Y ≅ W)
    (he : e.hom ≫ U.toBase ≫ (Z ↘ Spec (.of k)) = T.toBase ≫ f)
    (a : Additive (LineBundleClass X) × (Fin n → ℤ))
    (b : Additive (LineBundleClass Z) × (Fin m → ℤ))
    (hab : pullback e.hom (U.picardHom b).toMul = (T.picardHom a).toMul) :
    Chow.classIntersectionNumber k X a.1.toMul (mk (Scheme.canonicalBundle k X 2)) -
        Chow.classIntersectionNumber k Z b.1.toMul (mk (Scheme.canonicalBundle k Z 2)) =
      (∑ j, a.2 j) - ∑ j, b.2 j := by
  let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : W.Over (Spec (.of k)) := ⟨U.toBase ≫ (Z ↘ Spec (.of k))⟩
  let : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := hT.smoothOfRelativeDimension f
  let : SmoothOfRelativeDimension 2 (W ↘ Spec (.of k)) :=
    hU.smoothOfRelativeDimension (Z ↘ Spec (.of k))
  let : e.hom.IsOver (Spec (.of k)) := ⟨he⟩
  have h := Chow.classIntersectionNumber_pullback_of_isIso k e.hom
    (U.picardHom b).toMul (mk (Scheme.canonicalBundle k W 2))
  rw [hab, pullback_mk, mk_pullback_canonicalBundle] at h
  rw [hT.classIntersectionNumber_picardHom_canonicalBundle k a,
    hU.classIntersectionNumber_picardHom_canonicalBundle k b] at h
  omega

/-- When a resolved elementary link preserves the resolved line class and replaces
the order at stage `j` by `b - m` at the first reverse center, the anticanonical
degree of the base line class changes by `b - 2 * m`. The remaining orders keep
their relative positions. The formula includes a zero pivot order and applies
regardless of the self-intersections of the two ruling sections. See
[Lutz, Proposition 8.11](https://arxiv.org/pdf/2005.05010v3#page=72). -/
theorem IsClosedPointTower.classIntersectionNumber_canonicalBundle_sub_of_elementaryTransform
    {k : Type u} [Field k] [IsAlgClosed k]
    {X X' Y Y' : Scheme.{u}} [X.Over (Spec (.of k))] [X'.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 2 (X' ↘ Spec (.of k))]
    [IsIntegral X] [IsIntegral X'] [X.IsProjectiveOver k] [X'.IsProjectiveOver k]
    {n : ℕ} {T : BlowupTower X (n + 1) Y} {U : BlowupTower X' (1 + n) Y'}
    (hT : IsClosedPointTower X T) (hU : IsClosedPointTower X' U) (e : Y ≅ Y')
    (he : e.hom ≫ U.toBase ≫ (X' ↘ Spec (.of k)) = T.toBase ≫ (X ↘ Spec (.of k)))
    (a : Additive (LineBundleClass X)) (a' : Additive (LineBundleClass X'))
    (x : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (b : ℤ)
    (hclass : pullback e.hom
      (U.picardHom (a', Fin.append (fun _ : Fin 1 ↦ -b - x j) (x ∘ j.succAbove))).toMul =
      (T.picardHom (a, x)).toMul) :
    Chow.classIntersectionNumber k X a.toMul (mk (Scheme.canonicalBundle k X 2)) -
      Chow.classIntersectionNumber k X' a'.toMul (mk (Scheme.canonicalBundle k X' 2)) =
      b + 2 * x j := by
  have h := hT.classIntersectionNumber_canonicalBundle_sub_of_pullback_picardHom_eq
    k hU e he _ _ hclass
  rw [Fin.sum_univ_succAbove x j] at h
  simp only [Fin.sum_univ_add, Fin.sum_univ_one, Fin.append_left, Fin.append_right,
    Function.comp_apply] at h
  omega

/-- A class pulled back from the base pairs trivially with the exceptional correction
to the canonical class of a closed-point blowup tower. -/
theorem IsClosedPointTower.classIntersectionNumber_pullback_canonicalBundle
    [IsAlgClosed k] [IsIntegral X] [X.IsProjectiveOver k] (hT : IsClosedPointTower X T)
    (a : LineBundleClass X) :
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    let : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) :=
      hT.smoothOfRelativeDimension f
    Chow.classIntersectionNumber k Y (pullback T.toBase a) (mk (Scheme.canonicalBundle k Y 2)) =
      Chow.classIntersectionNumber k X a (mk (Scheme.canonicalBundle k X 2)) := by
  simpa only [picardHom_apply_zero_right, toMul_ofMul, Pi.zero_apply,
    Finset.sum_const_zero, sub_zero] using
      hT.classIntersectionNumber_picardHom_canonicalBundle k (Additive.ofMul a, 0)

/-- The canonical self-intersection falls by the length of a tower of point blowups. -/
theorem classIntersectionNumber_canonicalBundle [IsAlgClosed k] [IsIntegral X]
    [X.IsProjectiveOver k] (hT : IsClosedPointTower X T) :
    letI : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    letI : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) :=
      hT.smoothOfRelativeDimension f
    Chow.classIntersectionNumber k Y (mk (Scheme.canonicalBundle k Y 2))
        (mk (Scheme.canonicalBundle k Y 2)) =
      Chow.classIntersectionNumber k X (mk (Scheme.canonicalBundle k X 2))
        (mk (Scheme.canonicalBundle k X 2)) -
        n := by
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have h := hT.classIntersectionNumber_picardHom_canonicalBundle k
    (Additive.ofMul (mk (Scheme.canonicalBundle k X 2)), fun _ ↦ 1)
  rw [← picardMarking_apply T hT f, picardMarking_canonicalClass] at h
  simpa only [toMul_ofMul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h

end TauCeti.AlgebraicGeometry.BlowupTower
