/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Grassmannian.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.Subobject
import QPainleve.RingTheory.Grassmannian.Comap
import TauCeti.RingTheory.Grassmannian.BaseChange

/-! # Testing subobject transport on Grassmannian points -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' : Scheme.{u}} {j : Y ⟶ X} {p : X' ⟶ X}
    [IsClosedImmersion j] [IsAffine Y]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [j.IsOver (Spec (.of R))]
    [X'.Over (Spec (.of S))]
    (H : IsPullback p (X' ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    {M N : X.Modules} [N.IsQuasicoherent]
    [((pullback j).obj M).IsQuasicoherent]
    (U : Subobject M) (V : Subobject N)
    [((pullback j).obj U).IsQuasicoherent] [((pullback j).obj V).IsQuasicoherent]

variable [IsIso ((pullbackPushforwardAdjunction j).unit.app (cokernel U.arrow))]
    [IsIso ((pullbackPushforwardAdjunction j).unit.app (cokernel V.arrow))]
    {k l : ℕ} (hU : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel U.arrow)))
    (hV : isVectorBundleOfRank (Spec (.of R)) l
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel V.arrow)))

local notation "P" => restrictionGrassmannian j U.arrow R hU
local notation "Q" => restrictionGrassmannian j V.arrow R hV

/-- If the closed restriction carries both quotients, the original Grassmannian
points give an incidence test valid on every test algebra, without flatness. -/
theorem pulled_factors_iff_map_restrictionGrassmannian_le
    (a : (pullback p).obj M ⟶ (pullback p).obj N) :
    (pulled p V).Factors ((pulled p U).arrow ≫ a) ↔
      ((P).toSubmodule.baseChange S).map (j.evaluateAffineRestriction H a) ≤
        (Q).toSubmodule.baseChange S := by
  rw [restrictionGrassmannian_toSubmodule, restrictionGrassmannian_toSubmodule]
  exact pulled_factors_iff_map_evaluateAffineRestriction_le H U V
    ((j.kernelSubobject_unit_le_iff_isIso_unit_cokernel V).mpr inferInstance) a

variable [M.IsQuasicoherent] (hW : isVectorBundleOfRank (Spec (.of R)) k
    ((pushforward (X ↘ Spec (.of R))).obj (cokernel V.arrow)))

omit [((pullback j).obj M).IsQuasicoherent] in
include H hU hW j in
/-- Equal quotient ranks turn one-sided transport by an isomorphism into equality.
The rank conditions are over the original base and the isomorphism is over the test
scheme. The restriction need not be flat over the base. -/
theorem mapIso_pulled_eq_iff_factors_of_isVectorBundleOfRank
    (a : (pullback p).obj M ≅ (pullback p).obj N) :
    Subobject.mapIsoToOrderIso a (pulled p U) = pulled p V ↔
      (pulled p V).Factors ((pulled p U).arrow ≫ a.hom) := by
  have hi := (j.bijective_evaluateAffineRestriction H a.hom).surjective
  have h := ((P).baseChange S).map_toSubmodule_le_iff_eq_of_surjective
    ((j.restrictionGrassmannian V.arrow R hW).baseChange S) hi
  rw [Module.Grassmannian.toSubmodule_baseChange, Module.Grassmannian.toSubmodule_baseChange] at h
  rw [pulled_factors_iff_map_restrictionGrassmannian_le (j := j) H U V hU hW, h,
    restrictionGrassmannian_toSubmodule, restrictionGrassmannian_toSubmodule]
  exact mapIso_pulled_eq_iff_map_evaluateAffineRestriction_eq H U V
    ((j.kernelSubobject_unit_le_iff_isIso_unit_cokernel U).mpr inferInstance)
    ((j.kernelSubobject_unit_le_iff_isIso_unit_cokernel V).mpr inferInstance) a

end AlgebraicGeometry.Scheme.Hom
