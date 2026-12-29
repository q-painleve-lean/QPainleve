/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Fiberwise
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.CategoryTheory.Adjunction.EpiCounit

/-!
# Recovering a bundle by relative evaluation

If sections commute with passage to fibers and the bundle on each fiber
comes from its residue field, evaluation is surjective. A rank bound makes
evaluation an isomorphism. The same argument applies to a covering family
of base changes and requires no reducedness of the base.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

variable (f : X ⟶ S)

/-- A generating family gives a surjective evaluation relative to any base. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.epi_counit_of_generatingSections
    {M : X.Modules} (σ : M.GeneratingSections) :
    Epi ((pullbackPushforwardAdjunction f).counit.app M) := by
  rw [← Adjunction.epiCounit_iff, Adjunction.epiCounit_iff_exists_epi]
  let N : X.Modules := SheafOfModules.free σ.I
  let V : S.Modules := SheafOfModules.free σ.I
  let e : (pullback f).obj V ≅ N := SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom σ.I
  let π : N ⟶ M := σ.π
  have : Epi π := σ.epi
  exact ⟨V, e.hom ≫ π, inferInstance⟩

/-- A sheaf that is relatively generated on every fiber is
relatively generated over the base, provided sections specialize
surjectively to each fiber. -/
theorem epi_counit_of_epi_fibers (M : X.Modules) [M.IsFiniteType] [M.IsQuasicoherent]
    [((pushforward f).obj M).IsQuasicoherent]
    (hb : ∀ s : S, Epi ((pushforwardBaseChange
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).toCommSq).app M))
    (he : ∀ s : S, Epi ((pullbackPushforwardAdjunction (f.fiberToSpecResidueField s)).counit.app
      ((pullback (f.fiberι s)).obj M))) :
    Epi ((pullbackPushforwardAdjunction f).counit.app M) :=
  Hom.epi_of_forall_epi_pullback_of_jointlySurjective
    (N := M) (M := (pullback f).obj ((pushforward f).obj M))
    _ f.fiberι (fun x ↦ ⟨f x, f.asFiber x, f.fiberι_asFiber x⟩) fun s ↦ by
      let w : CommSq (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
        (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).toCommSq
      have : Epi ((pushforwardBaseChange w).app M) := hb s
      have := he s
      exact epi_of_epi_fac (pullback_map_pushforwardBaseChange_app_comp_counit w M).symm

/-- Fiberwise generation and surjective specialization of sections make evaluation
an isomorphism when the rank of the direct image does not exceed the bundle rank. -/
theorem isIso_counit_of_epi_fibers_of_rank_le (E : FiniteLocallyFreeSheaf X)
    (hP : isFiniteLocallyFree S ((pushforward f).obj E.obj))
    (hr : ∀ x : X, FiniteLocallyFreeSheaf.rank ⟨_, hP⟩ (f x) ≤ E.rank x)
    (hb : ∀ s : S, Epi ((pushforwardBaseChange
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).toCommSq).app E.obj))
    (hepi : ∀ s : S, Epi ((pullbackPushforwardAdjunction (f.fiberToSpecResidueField s)).counit.app
      ((pullback (f.fiberι s)).obj E.obj))) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app E.obj) := by
  have : ((pushforward f).obj E.obj).IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree _ hP
  have := epi_counit_of_epi_fibers f E.obj hb hepi
  have he := isFiniteLocallyFree_pullback f hP
  apply Hom.isIso_of_epi_of_rank_le (E := ⟨_, he⟩) (F := E)
  intro x
  rw [FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply f ⟨_, hP⟩ he x]
  exact hr x

/-- If sections specialize onto sections of the fibers, a fiberwise trivial
bundle is recovered by the canonical evaluation map as soon as the rank of
the direct image is bounded above by that of the bundle. -/
theorem isIso_counit_of_fiberwise_pullback (E : FiniteLocallyFreeSheaf X)
    (hP : isFiniteLocallyFree S ((pushforward f).obj E.obj))
    (hr : ∀ x : X, FiniteLocallyFreeSheaf.rank ⟨_, hP⟩ (f x) ≤ E.rank x)
    (hb : ∀ s : S, Epi ((pushforwardBaseChange
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).toCommSq).app E.obj))
    (ht : ∀ s : S, ∃ V : (Spec (S.residueField s)).Modules,
      Nonempty ((pullback (f.fiberToSpecResidueField s)).obj V ≅
        (pullback (f.fiberι s)).obj E.obj)) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app E.obj) := by
  refine isIso_counit_of_epi_fibers_of_rank_le f E hP hr hb fun s ↦ ?_
  obtain ⟨V, ⟨e⟩⟩ := ht s
  let adj := pullbackPushforwardAdjunction (f.fiberToSpecResidueField s)
  exact adj.epiCounit_iff.mp (adj.epiCounit_iff_exists_epi.mpr ⟨V, e.hom, inferInstance⟩)

end AlgebraicGeometry.Scheme.Modules
