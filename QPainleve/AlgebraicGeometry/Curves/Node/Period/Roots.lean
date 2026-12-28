/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.BoundaryRestriction

import QPainleve.AlgebraicGeometry.Chow.Ample
import QPainleve.AlgebraicGeometry.LineBundle.Ample

/-!
# Boundary restriction and internal curves

An internal curve has trivial restriction to the boundary. In particular, a period
that avoids one on classes of square `-2` excludes internal curves of square `-2`,
as used in the period arguments of [Gross, Hacking and Keel, §2][GHK].

[GHK]: https://arxiv.org/html/1211.6367v5#S2
-/

public section

open AlgebraicGeometry TopologicalSpace TauCeti TauCeti.AlgebraicGeometry LineBundleClass

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

section Period

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  {D : X.IdealSheafData} [PrestableFamily (D.subscheme ↘ Spec (.of k))]
  (hD : D.IsEffectiveCartier)
  (hgenus : ∀ v : irreducibleComponents (D.subscheme.singularLocus k).blowup,
    (D.subscheme.blowupComponent (K := k) v).toScheme.genus k = 0)

local notation "s" => (X ↘ Spec (CommRingCat.of k))

/-- The class of a prime curve disjoint from the boundary belongs to the boundary
orthogonal lattice and restricts trivially. -/
theorem restrictBoundaryOrthogonal_eq_one_of_disjoint_primeDivisor (q : CodimensionOnePoint X)
    (hq : Disjoint (closure {(q : X)}) (D.support : Set X)) :
    let : IsNoetherian X := isNoetherian_of_finiteType s
    let := (s).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    ∃ hqK : Additive.ofMul (primeDivisorClass q) ∈ D.boundaryOrthogonal k,
      hD.restrictBoundaryOrthogonal hgenus (Multiplicative.ofAdd ⟨_, hqK⟩) = 1 := by
  intro _ _
  rw [primeDivisorClass_def]
  exact hD.restrictBoundaryOrthogonal_eq_one_of_disjoint hgenus
    (isEffectiveCartier_vanishingIdeal_closure_singleton q.property)
    (by simpa only [coe_support_vanishingIdeal, Closeds.coe_mk] using hq.symm)

/-- A boundary restriction avoiding one on all classes of square `-2` excludes internal
prime curves of square `-2`. -/
theorem primeDivisorClass_self_ne_neg_two_of_restriction_ne_one
    (hroot : ∀ x : D.boundaryOrthogonal k,
      Chow.intersectionBilinForm k X x.val x.val = -2 →
        hD.restrictBoundaryOrthogonal hgenus (Multiplicative.ofAdd x) ≠ 1)
    (q : CodimensionOnePoint X) (hq : Disjoint (closure {(q : X)}) (D.support : Set X)) :
    let : IsNoetherian X := isNoetherian_of_finiteType s
    let := (s).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
    Chow.classIntersectionNumber k X (primeDivisorClass q) (primeDivisorClass q) ≠ -2 := by
  intro _ _
  obtain ⟨hqK, hperiod⟩ := hD.restrictBoundaryOrthogonal_eq_one_of_disjoint_primeDivisor hgenus q hq
  exact fun hsq ↦ hroot ⟨_, hqK⟩
    (by simpa only [Chow.intersectionBilinForm_apply, toMul_ofMul] using hsq) hperiod

/-- If boundary restriction is injective, the boundary meets every prime curve. -/
theorem not_disjoint_primeDivisor_of_restrictBoundaryOrthogonal_injective
    (hinj : Function.Injective (hD.restrictBoundaryOrthogonal hgenus)) (q : CodimensionOnePoint X) :
    ¬Disjoint (closure {(q : X)}) (D.support : Set X) := by
  intro hq
  let : IsNoetherian X := isNoetherian_of_finiteType s
  let := (s).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
  obtain ⟨hqK, hperiod⟩ := hD.restrictBoundaryOrthogonal_eq_one_of_disjoint_primeDivisor hgenus q hq
  have heq := hinj (hperiod.trans ((hD.restrictBoundaryOrthogonal hgenus).map_one).symm)
  have hclass := congrArg (fun a : Multiplicative (D.boundaryOrthogonal k) ↦ a.toAdd.val.toMul) heq
  obtain ⟨H₀, hH⟩ := Scheme.IsProjectiveOver.exists_isAmple k X
  let H := LineBundleClass.mk H₀
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension s (n := 2)
  have hpos := Chow.classIntersectionNumber_primeDivisorClass_pos_of_isAmple k hdim q hH
  have hqOne : primeDivisorClass q = 1 := hclass
  exact (ne_of_gt hpos) (by rw [hqOne, Chow.classIntersectionNumber_one_left])

end Period

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
