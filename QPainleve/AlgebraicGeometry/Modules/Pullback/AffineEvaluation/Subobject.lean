/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.Basic
public import QPainleve.AlgebraicGeometry.Modules.Sections.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Subobject.BaseChange.AffineRange

/-! # Transport of subobjects on an affine closed restriction -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' : Scheme.{u}} (j : Y ⟶ X) {p : X' ⟶ X}
    [IsClosedImmersion j] [IsAffine Y]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [j.IsOver (Spec (.of R))]
    [X'.Over (Spec (.of S))]
    (H : IsPullback p (X' ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    {M N : X.Modules} [N.IsQuasicoherent]
    (U : Subobject M) (V : Subobject N)
    [((pullback j).obj U).IsQuasicoherent] [((pullback j).obj V).IsQuasicoherent]

attribute [local instance] overBase

local notation "η" => Adjunction.unit (pullbackPushforwardAdjunction j)

local notation "J" => pullback j

/-- Transport of subobjects can be tested on the scalar extensions of the
original ranges. Only the target subobject must contain the kernel of restriction.
The morphism itself may be defined just over the test algebra. -/
theorem pulled_factors_iff_map_evaluateAffineRestriction_le
    (hV : kernelSubobject ((η).app N) ≤ V)
    (a : (pullback p).obj M ⟶ (pullback p).obj N) :
    (pulled p V).Factors ((pulled p U).arrow ≫ a) ↔
      ((LinearMap.range (((J).map U.arrow).globalSectionsMap R)).baseChange S).map
        (j.evaluateAffineRestriction H a) ≤
          (LinearMap.range (((J).map V.arrow).globalSectionsMap R)).baseChange S := by
  let T := IsPullback.of_hasPullback j p
  let D := j.isPullback_fst_over_of_isOver H
  have : IsAffineHom p :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  have : IsAffine (Limits.pullback j p) := isAffine_of_isAffineHom (Limits.pullback.fst j p)
  let b := T.flip.toCommSq.restrictPullbackHom a
  have hb : (pullback (Limits.pullback.snd j p)).map a ≫
      (pullbackCompIsoOfCommSq T.flip.toCommSq).hom.app N =
      (pullbackCompIsoOfCommSq T.flip.toCommSq).hom.app M ≫ b := by
    rw [show b = _ from T.flip.toCommSq.restrictPullbackHom_eq a]
    simp
  have eU := D.bijective_cohomologyBaseChange_zero_of_isAffine ((J).obj U)
  have eV := D.bijective_cohomologyBaseChange_zero_of_isAffine ((J).obj V)
  rw [T.pulled_factors_iff_range_appₗ_top_le U V hV a b hb, evaluateAffineRestriction_def,
    D.toCommSq.map_tensorSectionsMap_le_iff _ _ eU.surjective eV.surjective]
  simp only [Functor.comp_map, IsMemLE.le_iff_mem_imp_mem, LinearMap.mem_range,
    Hom.globalSectionsMap_apply, Hom.appₗ_apply]
  rfl

/-- For an isomorphism there is an exact image test, without projectivity
or a rank hypothesis on the quotients. -/
theorem mapIso_pulled_eq_iff_map_evaluateAffineRestriction_eq [M.IsQuasicoherent]
    (hU : kernelSubobject ((η).app M) ≤ U) (hV : kernelSubobject ((η).app N) ≤ V)
    (a : (pullback p).obj M ≅ (pullback p).obj N) :
    Subobject.mapIsoToOrderIso a (pulled p U) = pulled p V ↔
      ((LinearMap.range (((J).map U.arrow).globalSectionsMap R)).baseChange S).map
        (j.evaluateAffineRestriction H a.hom) =
          (LinearMap.range (((J).map V.arrow).globalSectionsMap R)).baseChange S := by
  rw [Subobject.mapIso_eq_iff, le_antisymm_iff]
  have hi := (j.bijective_evaluateAffineRestriction H a.hom).injective
  refine and_congr ?_ ?_
  · exact (Iff.intro Subobject.factors_of_exists_le Subobject.exists_le_of_factors).trans
      (j.pulled_factors_iff_map_evaluateAffineRestriction_le H U V hV _)
  · refine (Iff.intro Subobject.factors_of_exists_le Subobject.exists_le_of_factors).trans ?_
    rw [j.pulled_factors_iff_map_evaluateAffineRestriction_le H V U hU,
      ← Submodule.map_le_map_iff_of_injective hi, ← Submodule.map_comp,
      ← j.evaluateAffineRestriction_comp H, a.inv_hom_id, evaluateAffineRestriction_id,
      Submodule.map_id]

end AlgebraicGeometry.Scheme.Hom
