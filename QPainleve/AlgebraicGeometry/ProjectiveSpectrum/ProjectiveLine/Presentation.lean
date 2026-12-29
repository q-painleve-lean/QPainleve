/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Evaluation.Relative
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalGeneration

/-!
# Linear presentations on the relative projective line

The two coefficient bundles are the direct images of the twist and
of the evaluation kernel tensored with the degree-one line.
-/

public section

open CategoryTheory.Limits (kernel)
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R] [IsNoetherianRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "P" => projectiveLine R
local notation "π" => (projectiveLine R ↘ Spec (CommRingCat.of R))
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d
local notation "ε(" M ")" => NatTrans.app (Adjunction.counit (pullbackPushforwardAdjunction π)) M
local notation "V(" M ")" => Functor.obj (pushforward π) M

/-- Every sufficiently positive twist of a vector bundle on the projective
line over a Noetherian ring admits the canonical relative linear presentation. -/
theorem eventually_shortExact_evaluationRelation (E : FiniteLocallyFreeSheaf P) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let M := E.obj ⊗ 𝒪(n)
      isFiniteLocallyFree (Spec (.of R)) (V(M)) ∧
      isFiniteLocallyFree (Spec (.of R)) (V(kernel ε(M) ⊗ 𝒪(1))) ∧
      (ShortComplex.mk _ _
        ((π).evaluationRelation_comp_counit (twistingLineBundleOne R) M)).ShortExact := by
  filter_upwards [Proj.eventually_exists_generatingSections_tensor_twistingSheaf
    (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) E.obj] with n hn
  obtain ⟨σ, hσ⟩ := hn
  let L : InvertibleSheaf P := ⟨𝒪(n), inferInstance⟩
  let B : FiniteLocallyFreeSheaf P := ⟨E.obj ⊗ 𝒪(n),
    (isFiniteLocallyFree P).prop_tensor E.property
      ((P).isInvertible_le_isFiniteLocallyFree _ L.property)⟩
  have H := (π).shortExact_evaluationRelation_of_projectiveLine_fibers B (twistingLineBundleOne R)
  rw [← twistingLineBundleOne_obj]
  refine H (fun s ↦ ?_) fun s ↦ ?_
  · let A := (Spec (.of R)).residueField s
    let : Algebra R A := (Spec.preimage ((Spec (.of R)).fromSpecResidueField s)).hom.toAlgebra
    obtain ⟨e, he, hp⟩ := exists_fiber_iso R s
    refine ⟨e, hp, ⟨?_⟩⟩
    rw [twistingLineBundleOne_obj, twistingLineBundleOne_obj]
    exact (pullbackCongr he).app _ ≪≫ pullbackBaseChangeProjectionTwistingSheafIso R A 1
  · let i := (π).fiberι s
    exact ⟨σ.map (SheafOfModules.pullback i.toRingCatSheafHom) (pullbackObjUnitIso i).symm,
      ⟨hσ.finite⟩⟩

end TauCeti.AlgebraicGeometry.projectiveLine
