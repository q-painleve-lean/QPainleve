/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Grassmannian.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.TransportIdeal
public import QPainleve.RingTheory.Grassmannian.MapIncidence
import QPainleve.AlgebraicGeometry.Modules.Sections.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite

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

section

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

end

variable (hU : isFiniteLocallyFree (Spec (.of R))
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel U.arrow)))
    (hV : isFiniteLocallyFree (Spec (.of R))
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel V.arrow)))

omit [((pullback j).obj V).IsQuasicoherent]
  [IsIso ((pullbackPushforwardAdjunction j).unit.app (cokernel V.arrow))] in
include hU in
/-- If the recovered source quotient has finite locally free direct image, finiteness
of the restriction and finite type of the restricted ambient source suffice when the
dual of the target quotient is finite. -/
theorem restrictionTransportIdeal_fg [IsFinite (Y ↘ Spec (.of R))]
    [((pullback j).obj M).IsFiniteType]
    [Module.Finite R (Module.Dual R (Γ((pullback j).obj N, ⊤) ⧸
      LinearMap.range (((pullback j).map V.arrow).globalSectionsMap R)))] :
    (j.restrictionTransportIdeal R f U V).FG := by
  have := finite_globalSections_of_isFiniteType_pushforward R ((pullback j).obj M)
  obtain ⟨hf, hp⟩ := j.finite_projective_quotient_range_restriction U.arrow R hU
  let P := LinearMap.range (((pullback j).map U.arrow).globalSectionsMap R)
  have : Module.FinitePresentation R (Γ((pullback j).obj M, ⊤) ⧸ P) :=
    Module.finitePresentation_of_projective _ _
  have hP : P.FG := by
    simpa using Module.FinitePresentation.fg_ker P.mkQ P.mkQ_surjective
  rw [restrictionTransportIdeal_def]
  exact Submodule.inclusionIdeal_fg _ _ (hP.map _)

variable [IsClosedImmersion j] [N.IsQuasicoherent]

omit [((pullback j).obj M).IsQuasicoherent]
  [IsIso ((pullbackPushforwardAdjunction j).unit.app (cokernel U.arrow))] in
include hV in
/-- The universal test needs only the target quotient to be recovered on the
restriction and to have finite locally free direct image. -/
theorem cutsOutOn_restrictionTransportIdeal_of_isFiniteLocallyFree :
    (j.restrictionTransportIdeal R f U V).CutsOutOn
      (R := R) (fun S _ _ ↦
        let p := Limits.pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R S)
        (pulled p V).Factors ((pulled p U).arrow ≫ (pullback p).map f)) := by
  have := (j.finite_projective_quotient_range_restriction V.arrow R hV).2
  exact j.cutsOutOn_restrictionTransportIdeal R f U V
    ((j.kernelSubobject_unit_le_iff_isIso_unit_cokernel V).mpr inferInstance)

end AlgebraicGeometry.Scheme.Hom
