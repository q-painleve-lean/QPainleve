/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Evaluation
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
  have : IsIso (adj.counit.app ((pullback f).obj V.obj)) := by
    have : IsIso ((pullback f).map (adj.unit.app V.obj) ≫
        adj.counit.app ((pullback f).obj V.obj)) := by
      rw [adj.left_triangle_components V.obj]
      infer_instance
    exact IsIso.of_isIso_comp_left ((pullback f).map (adj.unit.app V.obj)) _
  have : IsIso ((pullback f).map ((pushforward f).map e.hom) ≫ adj.counit.app M) := by
    rw [adj.counit_naturality e.hom]
    infer_instance
  exact IsIso.of_isIso_comp_left ((pullback f).map ((pushforward f).map e.hom))
    (adj.counit.app M)

/-- Fiberwise pullbacks give relative evaluation for a bundle and a finite
locally free direct image, provided sections commute with passage to fibers
and the structure maps of the fibers preserve functions. -/
theorem isIso_counit_of_isIso_fiberBaseChange (E : FiniteLocallyFreeSheaf X)
    (hP : isFiniteLocallyFree S ((pushforward f).obj E.obj))
    (hb : ∀ s : S, IsIso ((pushforwardBaseChange (f.fiberCommSq s)).app E.obj))
    (hf : ∀ s : S, ∀ U, IsIso ((f.fiberToSpecResidueField s).app U))
    (ht : ∀ s : S, ∃ V : FiniteLocallyFreeSheaf (Spec (S.residueField s)),
      Nonempty ((pullback (f.fiberToSpecResidueField s)).obj V.obj ≅
        (pullback (f.fiberι s)).obj E.obj)) :
    IsIso ((pullbackPushforwardAdjunction f).counit.app E.obj) := by
  have he := isFiniteLocallyFree_pullback f hP
  apply (Hom.isIso_iff_forall_isIso_pullback_fiberι (E := ⟨_, he⟩) (F := E) _ f).mpr
  intro s
  have := hb s
  apply (Arrow.isIso_iff_isIso_of_isIso (pullbackCounitArrowIso (f.fiberCommSq s) E.obj).hom).mpr
  obtain ⟨V, ⟨e⟩⟩ := ht s
  exact isIso_counit_of_iso_pullback_of_isIso_app _ (hf s) V e

/-- If evaluation recovers a module from a vector bundle of sections, the
canonical comparison on sections is invertible over any changed base on
which functions descend. The change of base need not be flat. -/
theorem isIso_pushforwardBaseChange_app_of_isIso_counit
    {X' S' : Scheme.{u}} {p : X' ⟶ X} {q : S' ⟶ S} {g : X' ⟶ S'}
    (w : CommSq p g f q) (M : X.Modules)
    (hP : isFiniteLocallyFree S ((pushforward f).obj M))
    (he : IsIso ((pullbackPushforwardAdjunction f).counit.app M))
    (hg : ∀ U, IsIso (g.app U)) :
    IsIso ((pushforwardBaseChange w).app M) := by
  let adj := pullbackPushforwardAdjunction g
  let V : FiniteLocallyFreeSheaf S' := ⟨_, isFiniteLocallyFree_pullback q hP⟩
  let α := (pushforwardBaseChange w).app M
  have ht : IsIso ((adj.homEquiv _ _).symm α) := by
    rw [Adjunction.homEquiv_symm_apply, pullback_map_pushforwardBaseChange_app_comp_counit]
    infer_instance
  have : IsIso (adj.unit.app ((pushforward f ⋙ pullback q).obj M)) :=
    g.isIso_unit_app_of_isFiniteLocallyFree hg V
  change IsIso α
  rw [← (adj.homEquiv _ _).apply_symm_apply α, adj.homEquiv_apply]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
