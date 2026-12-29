/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Graph
public import TauCeti.AlgebraicGeometry.ResidueField

/-! # The unique rational point of the support over a graph neighbourhood -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    (f : X ⟶ S) (n : ℤ) (K : DerivedCategory X.Modules)

/-- The supported part of the total space over any graph chart is the
image of a section over that chart, as a subset of the original space. -/
theorem exists_section_range_of_le_derivedGraphLineLocus {U : S.Opens}
    (hU : U ≤ f.derivedGraphLineLocus n (Core.mk K)) :
    ∃ i : U.toScheme ⟶ X, i ≫ f = U.ι ∧ IsImmersion i ∧
      f ⁻¹' (U : Set S) ∩ cohomologySupport K = Set.range i ∧
      f ⁻¹' (U : Set S) ∩ closure (cohomologySupport K) = Set.range i := by
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  let j := (f ⁻¹ᵁ U).ι
  obtain ⟨t, ht, L, ⟨e⟩⟩ := ((f ∣_ U).singleCore_graphLineProperty_iff_exists_closed n _).mp
    ((f.le_derivedGraphLineLocus_iff n _ U).mp hU)
  have he : cohomologySupport (j.derivedRestrict.obj K) = Set.range t.section_ :=
    t.section_.cohomologySupport_eq_range t.section_.isClosedEmbedding L e
  rw [cohomologySupport_derivedRestrict] at he
  refine ⟨t.section_ ≫ j, by rw [Category.assoc, ← morphismRestrict_ι, t.id_assoc],
    inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ← he,
      Set.image_preimage_eq_range_inter, Scheme.Opens.range_ι]
    rfl
  · have hc : j ⁻¹' closure (cohomologySupport K) = Set.range t.section_ := by
      rw [j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous, he,
        t.section_.isClosedEmbedding.isClosed_range.closure_eq]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ← hc,
      Set.image_preimage_eq_range_inter, Scheme.Opens.range_ι]
    rfl

/-- The fiber of the support over a point of the graph locus is a
singleton with unchanged residue field. Even the closure of the support
has no other points in the fiber. -/
theorem exists_singleton_and_isIso_residueFieldMap_of_mem_derivedGraphLineLocus
    {s : S} (hs : s ∈ f.derivedGraphLineLocus n (Core.mk K)) :
    ∃ x : X, x ∈ cohomologySupport K ∧
      f ⁻¹' {s} ∩ closure (cohomologySupport K) = {x} ∧ IsIso (f.residueFieldMap x) := by
  let U := f.derivedGraphLineLocus n (Core.mk K)
  obtain ⟨i, hi, -, he, hc⟩ :=
    f.exists_section_range_of_le_derivedGraphLineLocus n K (U := U) le_rfl
  let u : U.toScheme := ⟨s, hs⟩
  have hr (v : U.toScheme) : f (i v) = v.val := by rw [← Scheme.Hom.comp_apply, hi]; rfl
  have : IsOpenImmersion (i ≫ f) := hi.symm ▸ inferInstanceAs (IsOpenImmersion U.ι)
  have hx : i u ∈ cohomologySupport K := (show i u ∈ f ⁻¹' (U : Set S) ∩ cohomologySupport K by
    rw [he]; exact Set.mem_range_self _).2
  refine ⟨i u, hx, ?_, i.isIso_residueFieldMap_of_comp f u⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hfx : f x = s := hx.1
    obtain ⟨v, rfl⟩ := (show x ∈ Set.range i from
      hc ▸ (show x ∈ f ⁻¹' (U : Set S) ∩ closure (cohomologySupport K) from
        ⟨show f x ∈ U by rwa [hfx], hx.2⟩))
    exact congrArg i (show v = u from Subtype.ext ((hr v).symm.trans hfx))
  · apply Set.singleton_subset_iff.mpr
    exact ⟨hr u, subset_closure hx⟩

end AlgebraicGeometry.Scheme.Hom
