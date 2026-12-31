/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Evaluation.Basic
import QPainleve.AlgebraicGeometry.Modules.Pullback.FiniteLocallyFree

/-!
# Evaluation and arbitrary base change

For bundles recovered from the base by evaluation, the comparison on
sections is automatically invertible after a change of base if functions
on the new total space come from the new base. This is a statement about
the canonical comparison, deduced from the adjunction unit and counit.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

variable (f : X ⟶ S)

/-- When the structure sheaf has no additional relative functions,
evaluation is invertible on a bundle pulled back from the target. -/
theorem isIso_counit_of_iso_pullback_of_isIso_app (hf : ∀ U, IsIso (f.app U))
    (V : FiniteLocallyFreeSheaf S) {M : X.Modules} (e : (pullback f).obj V.obj ≅ M) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app M) := by
  let adj := pullbackPushforwardAdjunction f
  have := f.isIso_unit_app_of_isFiniteLocallyFree hf V
  have := IsIso.of_isIso_fac_left (adj.left_triangle_components V.obj)
  exact IsIso.of_isIso_fac_left (adj.counit_naturality e.hom)

/-- For a specializing map, evaluation can be tested after base changes
whose images contain a specialization of each point of the target,
provided the direct image comparison is invertible there. -/
theorem isIso_counit_iff_of_isIso_pushforwardBaseChange_of_specializes
    (hf : SpecializingMap f)
    (E : FiniteLocallyFreeSheaf X)
    (hP : isFiniteLocallyFree X ((pullback f).obj ((pushforward f).obj E.obj)))
    {J : Type*} {T Y : J → Scheme.{u}} {g : ∀ j, T j ⟶ S}
    {i : ∀ j, Y j ⟶ X} {p : ∀ j, Y j ⟶ T j}
    (H : ∀ j, IsPullback (i j) (p j) f (g j))
    (hc : ∀ s : S, ∃ j, ∃ y : T j, s ⤳ g j y)
    (hb : ∀ j, IsIso ((pushforwardBaseChange (H j).toCommSq).app E.obj)) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app E.obj) ↔
      ∀ j, IsIso ((pullbackPushforwardAdjunction (p j)).counit.app
        ((pullback (i j)).obj E.obj)) := by
  have ht (x : X) : ∃ j, ∃ y : Y j, x ⤳ i j y := by
    obtain ⟨j, t, ht⟩ := hc (f x)
    obtain ⟨z, hz, hf⟩ := hf ht
    obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback (H j) z t hf
    exact ⟨j, y, hy.symm ▸ hz⟩
  rw [Hom.isIso_iff_forall_isIso_pullback_of_specializes (E := ⟨_, hP⟩) (F := E) _ i ht]
  apply forall_congr'
  intro j
  have := hb j
  exact Arrow.isIso_iff_isIso_of_isIso (pullbackCounitArrowIso (H j).toCommSq E.obj).hom

/-- When sections commute with passage to fibers, the evaluation map is
invertible exactly when evaluation on each fiber is invertible. -/
theorem isIso_counit_iff_of_isIso_fiberBaseChange (E : FiniteLocallyFreeSheaf X)
    (hP : isFiniteLocallyFree X ((pullback f).obj ((pushforward f).obj E.obj)))
    (hb : ∀ s : S, IsIso ((pushforwardBaseChange
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).toCommSq).app E.obj)) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app E.obj) ↔
      ∀ s : S, IsIso ((pullbackPushforwardAdjunction (f.fiberToSpecResidueField s)).counit.app
        ((pullback (f.fiberι s)).obj E.obj)) := by
  rw [Hom.isIso_iff_forall_isIso_pullback_fiberι (E := ⟨_, hP⟩) (F := E) _ f]
  apply forall_congr'
  intro s
  let w : CommSq (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).toCommSq
  have : IsIso ((pushforwardBaseChange w).app E.obj) := hb s
  exact Arrow.isIso_iff_isIso_of_isIso (pullbackCounitArrowIso w E.obj).hom

/-- Fiberwise pullbacks give relative evaluation for a bundle whose
pulled-back direct image is finite locally free, provided sections commute with passage to fibers
and the structure maps of the fibers preserve functions. -/
theorem isIso_counit_of_isIso_fiberBaseChange (E : FiniteLocallyFreeSheaf X)
    (hP : isFiniteLocallyFree X ((pullback f).obj ((pushforward f).obj E.obj)))
    (hb : ∀ s : S, IsIso ((pushforwardBaseChange
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).toCommSq).app E.obj))
    (hf : ∀ s : S, ∀ U, IsIso ((f.fiberToSpecResidueField s).app U))
    (ht : ∀ s : S, ∃ V : FiniteLocallyFreeSheaf (Spec (S.residueField s)),
      Nonempty ((pullback (f.fiberToSpecResidueField s)).obj V.obj ≅
        (pullback (f.fiberι s)).obj E.obj)) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app E.obj) := by
  apply (isIso_counit_iff_of_isIso_fiberBaseChange f E hP hb).mpr
  intro s
  obtain ⟨V, ⟨e⟩⟩ := ht s
  exact isIso_counit_of_iso_pullback_of_isIso_app _ (hf s) V e

/-- When functions on the new total space descend, base change for the direct
image of a module is equivalent to the pulled-back evaluation inducing an
isomorphism on direct images. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_pushforwardBaseChange_app_iff_of_isIso_app
    {X' S' : Scheme.{u}} {p : X' ⟶ X} {q : S' ⟶ S} {g : X' ⟶ S'}
    (w : CommSq p g f q) (M : X.Modules)
    (hP : isFiniteLocallyFree S' ((pushforward f ⋙ pullback q).obj M))
    (hg : ∀ U, IsIso (g.app U)) :
    IsIso ((pushforwardBaseChange w).app M) ↔
    IsIso ((pushforward g).map ((pullback p).map
      ((pullbackPushforwardAdjunction f).counit.app M))) := by
  let adj := pullbackPushforwardAdjunction g
  let V : FiniteLocallyFreeSheaf S' := ⟨_, hP⟩
  let α := (pushforwardBaseChange w).app M
  have : IsIso (adj.unit.app ((pushforward f ⋙ pullback q).obj M)) :=
    g.isIso_unit_app_of_isFiniteLocallyFree hg V
  have h := (adj.homEquiv _ _).apply_symm_apply α
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_symm_apply,
    pullback_map_pushforwardBaseChange_app_comp_counit, Functor.map_comp, ← Category.assoc] at h
  change IsIso α ↔ _
  rw [← h, isIso_comp_left_iff]

/-- If evaluation recovers a module, the comparison on sections is invertible
over a changed base where functions descend and the pulled-back direct image
is finite locally free. The change of base need not be flat. -/
theorem isIso_pushforwardBaseChange_app_of_isIso_counit
    {X' S' : Scheme.{u}} {p : X' ⟶ X} {q : S' ⟶ S} {g : X' ⟶ S'}
    (w : CommSq p g f q) (M : X.Modules)
    (hP : isFiniteLocallyFree S' ((pushforward f ⋙ pullback q).obj M))
    (he : IsIso ((pullbackPushforwardAdjunction f).counit.app M))
    (hg : ∀ U, IsIso (g.app U)) :
    IsIso ((pushforwardBaseChange w).app M) := by
  rw [f.isIso_pushforwardBaseChange_app_iff_of_isIso_app w M hP hg]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
