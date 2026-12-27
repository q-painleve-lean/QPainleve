/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Free
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Grauert
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.FiberVanishing
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Sections in families of curves of arithmetic genus zero

First cohomology on the fibers vanishes for quotients of trivial bundles
when the structure sheaf has no first cohomology. Applied to a proper family
this controls finite local freeness and arbitrary change of base, even at
a nonreduced base.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

section

variable [LocallyOfFiniteType f] [QuasiCompact f] [IsAffineHom (pullback.diagonal f)]
    [RelativeDimensionLE 1 f] (M : X.Modules) [M.IsQuasicoherent]
    (h₀ : ∀ s : S, Subsingleton (Cohomology (SheafOfModules.unit (f.fiber s).ringCatSheaf) 1))
    (hgen : ∀ s : S, ∃ σ : ((Scheme.Modules.pullback (f.fiberι s)).obj M).GeneratingSections,
      σ.IsFiniteType)

include h₀ hgen in
/-- Sections generating on each fiber force first cohomology to vanish on
that fiber, provided the same vanishing holds for the structure sheaf. -/
theorem subsingleton_cohomology_one_fiber_of_generatingSections (s : S) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) 1) := by
  have : IsAffineHom (pullback.diagonal (f.fiberToSpecResidueField s)) :=
    IsAffineHom.diagonal_of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField s))
  have : IsNoetherian (f.fiber s) := isNoetherian_of_finiteType (f.fiberToSpecResidueField s)
  have := (f.fiberToSpecResidueField s).isAffineHom_diagonal_terminal_from
  obtain ⟨σ, hσ⟩ := hgen s
  exact subsingleton_cohomology_one_of_generatingSections
    (RelativeDimensionLE.topologicalKrullDim_fiber_le s) (h₀ s) σ

end

variable [IsProper f] [RelativeDimensionLE 1 f] [IsLocallyNoetherian S]
    (M : X.Modules) [M.IsFinitePresentation]
    (hM : ∀ x : X, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x))
    (h₀ : ∀ s : S, Subsingleton (Cohomology (SheafOfModules.unit (f.fiber s).ringCatSheaf) 1))
    (hgen : ∀ s : S, ∃ σ : ((Scheme.Modules.pullback (f.fiberι s)).obj M).GeneratingSections,
      σ.IsFiniteType)

include hM h₀ hgen

/-- Global generation on the fibers makes the direct image finite locally free
in a proper family of curves with vanishing first cohomology of the fiber structure sheaves. -/
theorem isFiniteLocallyFree_pushforward_of_fiberwise_generatingSections :
    isFiniteLocallyFree S ((pushforward f).obj M) :=
  f.isFiniteLocallyFree_pushforward_of_forall_subsingleton_cohomology_one_fiber M hM
    (f.subsingleton_cohomology_one_fiber_of_generatingSections M h₀ hgen)

/-- The rank of the direct image is the dimension of sections on the corresponding fiber. -/
theorem rank_pushforward_of_fiberwise_generatingSections (s : S) :
    FiniteLocallyFreeSheaf.rank
      ⟨_, f.isFiniteLocallyFree_pushforward_of_fiberwise_generatingSections M hM h₀ hgen⟩ s =
      fiberCohomologyFinrank M f 0 s :=
  f.rank_pushforward_eq_fiberCohomologyFinrank_of_subsingletonCohomologyAtChartClosedPoints M
    (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property) (iSup_affineOpens_eq_top S) hM
    (fun U ↦ (f.subsingletonCohomologyAtChartClosedPoints_iff M U.property 1).mpr
      fun x _ ↦ f.subsingleton_cohomology_one_fiber_of_generatingSections M h₀ hgen x.val) s

/-- For a bundle generated separately on each genus-zero curve fiber, relative
sections commute with arbitrary change of base. -/
theorem isIso_pushforwardBaseChange_app_of_fiberwise_generatingSections
    {T Z : Scheme.{u}} {g : T ⟶ S} {k : Z ⟶ X} {p : Z ⟶ T}
    (H : IsPullback k p f g) :
    IsIso ((pushforwardBaseChange H.toCommSq).app M) :=
  f.isIso_pushforwardBaseChange_app_of_subsingletonCohomologyAtChartClosedPoints M
    (fun U : S.affineOpens ↦ U.val) (fun U ↦ U.property) (fun _ x _ ↦ hM x)
    (fun U ↦ (f.subsingletonCohomologyAtChartClosedPoints_iff M U.property 1).mpr
      fun x _ ↦ f.subsingleton_cohomology_one_fiber_of_generatingSections M h₀ hgen x.val)
    (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) H

end AlgebraicGeometry.Scheme.Hom
