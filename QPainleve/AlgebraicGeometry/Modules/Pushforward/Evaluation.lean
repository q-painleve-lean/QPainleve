/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Fiberwise
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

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

/-- Evaluation is surjective on any module pulled back from the target.
This direction follows from the triangle identity and needs no condition
on the structure sheaf or the fibers. -/
theorem epi_counit_of_iso_pullback {M : X.Modules} {N : S.Modules}
    (e : (pullback f).obj N ≅ M) :
    Epi ((pullbackPushforwardAdjunction f).counit.app M) := by
  let adj := pullbackPushforwardAdjunction f
  have := epi_of_epi_fac (adj.left_triangle_components N)
  exact epi_of_epi_fac (adj.counit_naturality e.hom)

/-- Relative generation descends from a commutative square when the
coefficient comparison and the new evaluation map are both surjective. -/
theorem epi_pullback_map_counit_of_epi_pushforwardBaseChange
    {X' S' : Scheme.{u}} {p : X' ⟶ X} {q : S' ⟶ S} {g : X' ⟶ S'}
    (w : CommSq p g f q) (M : X.Modules)
    (hb : Epi ((pushforwardBaseChange w).app M))
    (he : Epi ((pullbackPushforwardAdjunction g).counit.app ((pullback p).obj M))) :
    Epi ((pullback p).map ((pullbackPushforwardAdjunction f).counit.app M)) :=
  epi_of_epi_fac (pullback_map_pushforwardBaseChange_app_comp_counit w M).symm

/-- The canonical square defining the residue fiber of a morphism. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.fiberCommSq (s : S) :
    CommSq (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
  ⟨f.fiber_fac s⟩

/-- A sheaf that is relatively generated on every fiber is
relatively generated over the base, provided sections specialize
surjectively to each fiber. -/
theorem epi_counit_of_epi_fibers (M : X.Modules) [M.IsFiniteType] [M.IsQuasicoherent]
    [((pushforward f).obj M).IsQuasicoherent]
    (hb : ∀ s : S, Epi ((pushforwardBaseChange (f.fiberCommSq s)).app M))
    (he : ∀ s : S, Epi ((pullbackPushforwardAdjunction (f.fiberToSpecResidueField s)).counit.app
      ((pullback (f.fiberι s)).obj M))) :
    Epi ((pullbackPushforwardAdjunction f).counit.app M) :=
  Hom.epi_of_forall_epi_pullback_of_jointlySurjective
    (N := M) (M := (pullback f).obj ((pushforward f).obj M))
    _ _ f.jointlySurjective_fiberι fun s ↦
      epi_pullback_map_counit_of_epi_pushforwardBaseChange f (f.fiberCommSq s) M (hb s) (he s)

/-- If sections specialize onto sections of the fibers, a fiberwise trivial
bundle is recovered by the canonical evaluation map as soon as the rank of
the direct image is bounded above by that of the bundle. -/
theorem isIso_counit_of_fiberwise_pullback (E : FiniteLocallyFreeSheaf X)
    (hP : isFiniteLocallyFree S ((pushforward f).obj E.obj))
    (hr : ∀ x : X, FiniteLocallyFreeSheaf.rank ⟨_, hP⟩ (f x) ≤ E.rank x)
    (hb : ∀ s : S, Epi ((pushforwardBaseChange (f.fiberCommSq s)).app E.obj))
    (ht : ∀ s : S, ∃ V : (Spec (S.residueField s)).Modules,
      Nonempty ((pullback (f.fiberToSpecResidueField s)).obj V ≅
        (pullback (f.fiberι s)).obj E.obj)) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app E.obj) := by
  have : ((pushforward f).obj E.obj).IsQuasicoherent := isQuasicoherent_of_isFiniteLocallyFree _ hP
  have := epi_counit_of_epi_fibers f E.obj hb fun s ↦ by
    obtain ⟨V, ⟨e⟩⟩ := ht s
    exact epi_counit_of_iso_pullback _ e
  have he := isFiniteLocallyFree_pullback f hP
  apply Hom.isIso_of_epi_of_rank_le (E := ⟨_, he⟩) (F := E)
  intro x
  rw [FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply f ⟨_, hP⟩ he x]
  exact hr x

end AlgebraicGeometry.Scheme.Modules
