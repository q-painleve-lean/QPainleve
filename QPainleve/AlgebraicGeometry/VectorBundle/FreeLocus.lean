/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.VectorBundle.FreeLocus
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Local freeness in codimension one

We extend freeness of stalks to an open neighbourhood and apply this to finite families
of subsheaves of vector bundles on normal integral locally Noetherian schemes.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

private theorem exists_isFiniteLocallyFree_of_free_stalk
    (M : X.Modules) [M.IsFinitePresentation] (x : X)
    (hx : Module.Free (X.presheaf.stalk x) (M.presheaf.stalk x)) :
    ∃ U : X.Opens, x ∈ U ∧ isFiniteLocallyFree U.toScheme (M.restrict U.ι) := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : Module.FinitePresentation Γ(X, V) Γ(M, V) :=
    finitePresentation_sections_of_isAffineOpen M V hV
  let y : V := ⟨x, hxV⟩
  have hy : hV.fromSpec (hV.primeIdealOf y) = x := hV.fromSpec_primeIdealOf y
  rw [← hy, M.exists_isFiniteLocallyFree_restrict_iff_mem_freeLocus hV]
  let := X.presheaf.algebra_section_stalk y
  let := M.moduleSectionStalk y
  let := M.isScalarTower_sectionStalk y
  have := hV.isLocalization_stalk y
  have := M.isLocalizedModule_germₗ y hV
  exact (Module.mem_freeLocus_of_isLocalization _ (X.presheaf.stalk y) _ (M.germₗ y)).2 hx

/-- A finitely presented module is finite locally free on an open neighbourhood of any
set of points at which its stalks are free. -/
theorem exists_isFiniteLocallyFree_pullback_of_free_stalk
    (M : X.Modules) [M.IsFinitePresentation] (s : Set X)
    (hs : ∀ x ∈ s, Module.Free (X.presheaf.stalk x) (M.presheaf.stalk x)) :
    ∃ U : X.Opens, s ⊆ U ∧ isFiniteLocallyFree U.toScheme ((pullback U.ι).obj M) := by
  choose V hxV hV using fun x : s ↦
    exists_isFiniteLocallyFree_of_free_stalk M x (hs x x.property)
  let U := ⨆ x, V x
  refine ⟨U, fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩, ?_⟩
  refine isFiniteLocallyFree_of_forall_exists_open _ fun y ↦ ?_
  obtain ⟨x, hy⟩ := Opens.mem_iSup.mp y.property
  let W := U.ι ⁻¹ᵁ V x
  refine ⟨W, hy, (isFiniteLocallyFree _).prop_of_iso
    ((restrictFunctorIsoPullback W.ι).app _).symm ?_⟩
  have h : Set.range ⇑(W.ι ≫ U.ι) ⊆ Set.range ⇑(V x).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact z.property
  have hp := isFiniteLocallyFree_pullback (IsOpenImmersion.lift (V x).ι (W.ι ≫ U.ι) h)
    ((isFiniteLocallyFree _).prop_of_iso ((restrictFunctorIsoPullback _).app M) (hV x))
  rw [← isFiniteLocallyFree_pullback_comp_iff, IsOpenImmersion.lift_fac,
    isFiniteLocallyFree_pullback_comp_iff] at hp
  exact hp

variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

/-- A finitely presented subsheaf of a vector bundle on a normal integral locally Noetherian
scheme is finite locally free on an open containing every point of codimension at most one. -/
theorem exists_isFiniteLocallyFree_pullback_of_mono
    {M E : X.Modules} [M.IsFinitePresentation] (hE : isFiniteLocallyFree X E)
    (f : M ⟶ E) [Mono f] :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ (∀ x : CodimensionOnePoint X, (x : X) ∈ U) ∧
      isFiniteLocallyFree U.toScheme ((pullback U.ι).obj M) := by
  let s := {x : X | IsPrincipalIdealRing (X.presheaf.stalk x)}
  have hs (x : X) (hx : x ∈ s) : Module.Free (X.presheaf.stalk x) (M.presheaf.stalk x) := by
    have : IsPrincipalIdealRing (X.presheaf.stalk x) := hx
    have : Module.Free (X.presheaf.stalk x) (E.presheaf.stalk x) :=
      FiniteLocallyFreeSheaf.free_stalk ⟨E, hE⟩ x
    exact Module.Free.of_equiv
      (LinearEquiv.ofInjective (Hom.stalkₗ f x) (Hom.stalkₗ_injective_of_mono f x)).symm
  obtain ⟨U, hU, hM⟩ := exists_isFiniteLocallyFree_pullback_of_free_stalk M s hs
  refine ⟨U, hU (inferInstanceAs (IsPrincipalIdealRing X.functionField)), fun x ↦ hU ?_, hM⟩
  have := IsNormalScheme.isDiscreteValuationRing_stalk (x : X) x.property
  exact inferInstanceAs (IsPrincipalIdealRing (X.presheaf.stalk (x : X)))

/-- Finitely many finitely presented subsheaves of vector bundles are simultaneously
finite locally free on an open containing every point of codimension at most one. -/
theorem exists_forall_isFiniteLocallyFree_pullback_of_mono
    {ι : Type*} [Finite ι] {M E : ι → X.Modules} [∀ i, (M i).IsFinitePresentation]
    (hE : ∀ i, isFiniteLocallyFree X (E i)) (f : ∀ i, M i ⟶ E i) [∀ i, Mono (f i)] :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ (∀ x : CodimensionOnePoint X, (x : X) ∈ U) ∧
      ∀ i, isFiniteLocallyFree U.toScheme ((pullback U.ι).obj (M i)) := by
  choose V hη hV hM using fun i ↦ exists_isFiniteLocallyFree_pullback_of_mono (hE i) (f i)
  have mem (x : X) (h : ∀ i, x ∈ V i) : x ∈ ⨅ i, V i := by
    rw [← SetLike.mem_coe, Opens.coe_iInf]
    exact Set.mem_iInter.mpr h
  refine ⟨⨅ i, V i, mem _ hη, fun x ↦ mem _ fun i ↦ hV i x, fun i ↦ ?_⟩
  have hp := isFiniteLocallyFree_pullback (X.homOfLE (iInf_le V i)) (hM i)
  rwa [← isFiniteLocallyFree_pullback_comp_iff, X.homOfLE_ι] at hp

end AlgebraicGeometry.Scheme.Modules
