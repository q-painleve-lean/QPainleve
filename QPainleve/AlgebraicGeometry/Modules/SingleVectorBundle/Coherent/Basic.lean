/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Criterion
public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Maximal

/-!
# Detecting shifted vector bundles without a perfection assumption

The global test only needs an upper bound. For openness of the fibre
condition one has to rule out contributions from arbitrarily low degrees.
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    {K : DerivedCategory X.Modules} (n : ℤ) (r : ℕ)

/-- A bounded above complex with finitely presented cohomology sheaves is
a shifted vector bundle exactly when all its derived fibres have the required
rank profile. This includes schemes with nonreduced local rings. -/
theorem isSingleVectorBundle_iff_forall_residueHomologyRank_of_DCoh
    (hK : DCoh X K) (hb : TStructure.t.minus K) :
    isSingleVectorBundle X n r K ↔
      ∀ (x : X) (i : ℤ), residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  rw [← singleVectorBundleLocus_eq_top_iff]
  constructor
  · intro h x
    apply residueHomologyRank_of_mem_singleVectorBundleLocus
    rw [h]
    trivial
  intro h
  refine top_unique fun x _ ↦ ?_
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let := HasDerivedCategory.standard (Spec Γ(X, U)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  let j := hU.fromSpec
  suffices Set.range j ⊆ singleVectorBundleLocus K n r from this (hU.range_fromSpec.symm ▸ hx)
  rw [range_subset_singleVectorBundleLocus_iff]
  have hc : DCoh _ (j.derivedRestrict.obj K) := DCoh.restrict j hK
  obtain ⟨P, ⟨e⟩⟩ := (DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff _).mpr
    (DCoh.le_DQCoh _ _ hc)
  have hP := (DCoh.mapDerivedCategory_tildeFunctor_obj_iff _ P).mp
    ((DCoh _).prop_of_iso e.symm hc)
  have hb' : TStructure.t.minus P := by
    obtain ⟨b, hb⟩ := hb
    refine ⟨b, ((tilde.functor _).isLE_mapDerivedCategory_obj_iff P b).mp ?_⟩
    have := (restrictFunctor j).mapDerivedCategory.isLE_obj TStructure.t TStructure.t K b
    exact TStructure.t.isLE_of_iso e.symm b
  rw [← (isSingleVectorBundle _ _ _).prop_iff_of_iso e,
    isSingleVectorBundle_mapDerivedCategory_tilde_iff,
    P.singleDegreeProperty_iff_forall_isMaximal hb' hP,
    ← preimage_setOf_residueHomologyRank n r e]
  exact fun _ _ ↦ h _

/-- For bounded complexes with finitely presented cohomology the fibre
condition gives a bundle presentation on a neighbourhood of the point. -/
theorem mem_singleVectorBundleLocus_iff_residueHomologyRank_of_DCohBounded
    (hK : DCohBounded X K) (x : X) :
    x ∈ singleVectorBundleLocus K n r ↔
      ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  refine ⟨residueHomologyRank_of_mem_singleVectorBundleLocus, fun h ↦ ?_⟩
  let V := {y : X | ∀ i, residueHomologyRank K y i = if i = n then (r : Cardinal) else 0}
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let := HasDerivedCategory.standard (Spec Γ(X, U)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  let j := hU.fromSpec
  have hc : DCohBounded _ (j.derivedRestrict.obj K) := DCohBounded.restrict j hK
  obtain ⟨P, ⟨e⟩⟩ := (DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff _).mpr
    (DCoh.le_DQCoh _ _ (DCohBounded.mem_iff.mp hc).1)
  obtain ⟨hP, ha, hb⟩ := (DCohBounded.mapDerivedCategory_tildeFunctor_obj_iff _ P).mp
    ((DCohBounded _).prop_of_iso e.symm hc)
  have ho : IsOpen (j ⁻¹' V) := by
    rw [show j ⁻¹' V = _ from preimage_setOf_residueHomologyRank n r e]
    exact P.isOpen_singleDegreeHomologyRankLocus_of_bounded hP ⟨ha, hb⟩ n r
  let W : X.Opens := ⟨j '' (j ⁻¹' V), j.isOpenEmbedding.isOpenMap _ ho⟩
  have hxW : x ∈ W := by
    change x ∈ j '' (j ⁻¹' V)
    rw [Set.image_preimage_eq_inter_range, show Set.range j = _ from hU.range_fromSpec]
    exact ⟨h, hx⟩
  let := HasDerivedCategory.standard W.toScheme.Modules
  have hw : DCohBounded _ (W.ι.derivedRestrict.obj K) := DCohBounded.restrict W.ι hK
  refine (mem_singleVectorBundleLocus_iff _ _ _).mpr ⟨W, hxW, ?_⟩
  obtain ⟨hc', -, hb'⟩ := DCohBounded.mem_iff.mp hw
  rw [isSingleVectorBundle_iff_forall_residueHomologyRank_of_DCoh n r hc' hb']
  intro y i
  rw [residueHomologyRank_derivedRestrict]
  exact (Set.image_preimage_subset j V y.property : y.val ∈ V) i

/-- The residue test at a point only needs bounded coherent cohomology on
some neighbourhood. Neither bound needs to be uniform on the whole scheme. -/
theorem mem_singleVectorBundleLocus_iff_residueHomologyRank_of_exists_DCohBounded
    (x : X) (hK : ∃ U : X.Opens, x ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      DCohBounded U (U.ι.derivedRestrict.obj K)) :
    x ∈ singleVectorBundleLocus K n r ↔
      ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  obtain ⟨U, hx, hc⟩ := hK
  let := HasDerivedCategory.standard U.toScheme.Modules
  have e := mem_singleVectorBundleLocus_iff_residueHomologyRank_of_DCohBounded n r hc ⟨x, hx⟩
  rw [singleVectorBundleLocus_derivedRestrict] at e
  refine e.trans (forall_congr' fun i ↦ ?_)
  exact Iff.of_eq (congrArg (· = if i = n then (r : Cardinal) else 0)
    (residueHomologyRank_derivedRestrict (K := K) U.ι ⟨x, hx⟩ i))

end AlgebraicGeometry.Scheme.Modules
