/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Fiber.Generation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Sections of bundles generated on projective-line fibers

The direct image is a vector bundle of sections and the canonical comparison
commutes with arbitrary base change. Only the abstract schemes of the
fibers and the existence of enough sections there are specified.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

/-- The structure sheaf of a scheme isomorphic to a projective line has
no first cohomology. The isomorphism need not respect a given base. -/
theorem subsingleton_cohomology_one_unit_of_iso {K : Type u} [Field K]
    {Y : Scheme.{u}} (e : projectiveLine K ≅ Y) :
    Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) := by
  let := overOfIso e
  have := isOver_hom_of_iso e
  have h : Subsingleton (Cohomology (𝟙_ (projectiveLine K).Modules) 1) :=
    (trivialCohomologyBaseLinearEquiv K _ 1).symm.injective.subsingleton
  exact (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso K _ 1).toEquiv.subsingleton_congr.mp
    ((subsingleton_cohomology_congr (pullbackObjUnitIso e.hom) 1).mpr h)

/-- A trivial bundle of rank indexed by I on a projective line has
precisely that many independent sections. -/
theorem finrank_cohomology_zero_of_iso_free {K : Type u} [Field K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] (e : projectiveLine K ≅ Y)
    [e.hom.IsOver (Spec (.of K))] {I : Type u} [Finite I]
    {M : Y.Modules} (h : M ≅ SheafOfModules.free I) :
    Module.finrank K (Cohomology M 0) = Nat.card I := by
  rw [finrank_cohomology_free K h, ← e.hom.finrank_cohomology_trivial_of_isIso K,
    projectiveLine.finrank_cohomology_zero_trivial, mul_one]

end TauCeti.AlgebraicGeometry.projectiveLine

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)
    (hP : ∀ s : S, Nonempty (projectiveLine (S.residueField s) ≅ f.fiber s))

/-- For a trivial restriction to a projective-line fiber, the rank of the
bundle at any point above the residue point equals the dimension of sections. -/
theorem fiberCohomologyFinrank_zero_of_iso_free_projectiveLine (E : FiniteLocallyFreeSheaf X)
    (s : S) (e : projectiveLine (S.residueField s) ≅ f.fiber s)
    (he : e.hom ≫ f.fiberToSpecResidueField s =
      (projectiveLine (S.residueField s) ↘ Spec (.of (S.residueField s))))
    {I : Type u} [Finite I]
    (h : (Scheme.Modules.pullback (f.fiberι s)).obj E.obj ≅ SheafOfModules.free I) (x : f.fiber s) :
    fiberCohomologyFinrank E.obj f 0 s = E.rank (f.fiberι s x) := by
  let := f.fiberOverSpecResidueField s
  have : e.hom.IsOver (Spec (.of (S.residueField s))) := ⟨he⟩
  let G : FiniteLocallyFreeSheaf (f.fiber s) :=
    ⟨_, isFiniteLocallyFree_pullback (f.fiberι s) E.property⟩
  have a : G.obj ≅ (FiniteLocallyFreeSheaf.free (f.fiber s) I).obj :=
    h ≪≫ eqToIso (FiniteLocallyFreeSheaf.free_obj _ _).symm
  have hG := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso
    (E := G) (F := FiniteLocallyFreeSheaf.free _ I) a) x
  rw [fiberCohomologyFinrank_def, projectiveLine.finrank_cohomology_zero_of_iso_free e h,
    ← FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply _ E G.property,
    hG, FiniteLocallyFreeSheaf.rank_free_apply]

include hP

/-- An abstract projective-line description on each residue fiber implies
relative dimension at most one. -/
theorem relativeDimensionLE_one_of_projectiveLine_fibers : RelativeDimensionLE 1 f := by
  refine ⟨fun s ↦ ?_⟩
  obtain ⟨e⟩ := hP s
  rw [← e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact (projectiveLine.isCurveOver (S.residueField s)).topologicalKrullDim_eq_one.le

variable [IsProper f] [Flat f] [IsLocallyNoetherian S] (E : FiniteLocallyFreeSheaf X)
    (hgen : ∀ s : S, ∃ σ : ((Scheme.Modules.pullback (f.fiberι s)).obj E.obj).GeneratingSections,
      σ.IsFiniteType)

section

include hgen

/-- A bundle generated on each projective-line fiber has finite locally free
direct image. A trivial bundle on each fiber has the required generators. -/
theorem isFiniteLocallyFree_pushforward_of_projectiveLine_fibers :
    isFiniteLocallyFree S ((pushforward f).obj E.obj) := by
  have := f.relativeDimensionLE_one_of_projectiveLine_fibers hP
  exact f.isFiniteLocallyFree_pushforward_of_fiberwise_generatingSections E.obj
    (fun x ↦ flat_stalk_over_target f E.obj x) (fun s ↦
      projectiveLine.subsingleton_cohomology_one_unit_of_iso (hP s).some) hgen

/-- Canonical base change for the direct image of a bundle generated on
each projective-line fiber. -/
theorem isIso_pushforwardBaseChange_app_of_projectiveLine_fibers
    {T Z : Scheme.{u}} {g : T ⟶ S} {k : Z ⟶ X} {p : Z ⟶ T}
    (H : IsPullback k p f g) :
    IsIso ((pushforwardBaseChange H.toCommSq).app E.obj) := by
  have := f.relativeDimensionLE_one_of_projectiveLine_fibers hP
  exact f.isIso_pushforwardBaseChange_app_of_fiberwise_generatingSections E.obj
    (fun x ↦ flat_stalk_over_target f E.obj x) (fun s ↦
      projectiveLine.subsingleton_cohomology_one_unit_of_iso (hP s).some) hgen H

end

omit hP in
/-- If the restrictions are trivial, pushforward preserves the bundle rank
at each point. The canonical direct image commutes with arbitrary base change. -/
theorem exists_pushforward_of_trivial_projectiveLine_fibers
    (he : ∀ s : S, ∃ e : projectiveLine (S.residueField s) ≅ f.fiber s,
      e.hom ≫ f.fiberToSpecResidueField s =
        (projectiveLine (S.residueField s) ↘ Spec (.of (S.residueField s))))
    (ht : ∀ s : S, ∃ n : ℕ, Nonempty ((Scheme.Modules.pullback (f.fiberι s)).obj E.obj ≅
      SheafOfModules.free (ULift.{u} (Fin n)))) :
    (∃ hp : isFiniteLocallyFree S ((pushforward f).obj E.obj),
      ∀ x : X, FiniteLocallyFreeSheaf.rank ⟨_, hp⟩ (f x) = E.rank x) ∧
    ∀ {T Z : Scheme.{u}} {g : T ⟶ S} {k : Z ⟶ X} {p : Z ⟶ T}
      (H : IsPullback k p f g), IsIso ((pushforwardBaseChange H.toCommSq).app E.obj) := by
  let hG : ∀ s : S, ∃ σ : ((Scheme.Modules.pullback (f.fiberι s)).obj E.obj).GeneratingSections,
      σ.IsFiniteType := by
    intro s
    obtain ⟨n, ⟨a⟩⟩ := ht s
    let d := SheafOfModules.free.generatingSections
      (R := (f.fiber s).ringCatSheaf) (ULift.{u} (Fin n))
    have : d.IsFiniteType := ⟨inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩
    refine ⟨SheafOfModules.GeneratingSections.equivOfIso a.symm d, ?_⟩
    exact SheafOfModules.GeneratingSections.isFiniteType_equivOfIso a.symm d
  have hP (s : S) : Nonempty (projectiveLine (S.residueField s) ≅ f.fiber s) :=
    ⟨(he s).choose⟩
  refine ⟨⟨f.isFiniteLocallyFree_pushforward_of_projectiveLine_fibers hP E hG, fun x ↦ ?_⟩,
    fun H ↦ f.isIso_pushforwardBaseChange_app_of_projectiveLine_fibers hP E hG H⟩
  have := f.relativeDimensionLE_one_of_projectiveLine_fibers hP
  have h := f.rank_pushforward_of_fiberwise_generatingSections E.obj
    (fun z ↦ flat_stalk_over_target f E.obj z) (fun s ↦
      projectiveLine.subsingleton_cohomology_one_unit_of_iso (hP s).some) hG (f x)
  obtain ⟨e, he⟩ := he (f x)
  obtain ⟨_, ⟨a⟩⟩ := ht (f x)
  exact h.trans ((f.fiberCohomologyFinrank_zero_of_iso_free_projectiveLine E _ e he a
    (f.asFiber x)).trans (congrArg E.rank (f.fiberι_asFiber x)))

end AlgebraicGeometry.Scheme.Hom
