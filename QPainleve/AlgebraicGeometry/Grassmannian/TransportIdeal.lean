/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Grassmannian.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.TransportIdeal
public import QPainleve.RingTheory.Grassmannian.MapIncidence

/-! # Incidence ideals for transport on a closed restriction -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsAffine Y]
    {R : Type u} [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [j.IsOver (Spec (.of R))]
    {M N : X.Modules} (f : M ⟶ N)
    [((pullback j).obj M).IsQuasicoherent]
    (U : Subobject M) (V : Subobject N)
    [((pullback j).obj U).IsQuasicoherent] [((pullback j).obj V).IsQuasicoherent]

variable [IsIso ((pullbackPushforwardAdjunction j).unit.app (cokernel U.arrow))]
    [IsIso ((pullbackPushforwardAdjunction j).unit.app (cokernel V.arrow))]


variable {k l : ℕ} (hU : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel U.arrow)))
    (hV : isVectorBundleOfRank (Spec (.of R)) l
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel V.arrow)))

variable [((pullback j).obj N).IsQuasicoherent]

local notation "P" => restrictionGrassmannian j U.arrow R hU
local notation "Q" => restrictionGrassmannian j V.arrow R hV

/-- When both quotients have constant rank over the base, the transport ideal is
the incidence ideal of the two associated Grassmannian points. -/
theorem restrictionTransportIdeal_eq_mapIncidenceLocus :
    j.restrictionTransportIdeal R f U V =
      (P).mapIncidenceLocus (((pullback j).map f).globalSectionsMap R) (Q) := by
  rw [restrictionTransportIdeal_def, Module.Grassmannian.mapIncidenceLocus_eq_inclusionIdeal,
    restrictionGrassmannian_toSubmodule, restrictionGrassmannian_toSubmodule]

end AlgebraicGeometry.Scheme.Hom
