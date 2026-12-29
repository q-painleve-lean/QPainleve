/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Restriction
import TauCeti.Topology.Sets.OpenCover

/-! # The largest open on which a complex is a graph line

The locus records a presentation on a neighbourhood, not just a condition
on a single fiber. Its universal property applies to all open immersions.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] (f : X ⟶ S)
    (n : ℤ) (K : Core (DerivedCategory X.Modules))

/-- The union of the opens admitting a graph-line presentation in degree `n`. -/
def derivedGraphLineLocus : S.Opens :=
  ⨆ U : S.Opens, ⨆ (_ : letI := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
      (f ∣_ U).graphLineProperty.singleCore n ((f ⁻¹ᵁ U).ι.derivedRestrict.core.obj K)), U

/-- The locus is the supremum of all admissible open charts. -/
theorem derivedGraphLineLocus_def :
    f.derivedGraphLineLocus n K =
      ⨆ U : S.Opens, ⨆ (_ : letI := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
          (f ∣_ U).graphLineProperty.singleCore n ((f ⁻¹ᵁ U).ι.derivedRestrict.core.obj K)), U := by
  rfl

theorem mem_derivedGraphLineLocus_iff {s : S} :
    s ∈ f.derivedGraphLineLocus n K ↔ ∃ U : S.Opens, s ∈ U ∧
      letI := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
      (f ∣_ U).graphLineProperty.singleCore n ((f ⁻¹ᵁ U).ι.derivedRestrict.core.obj K) := by
  simp only [derivedGraphLineLocus_def, TopologicalSpace.Opens.mem_iSup]
  exact exists_congr fun _ ↦ by simp [and_comm]

variable {T Y : Scheme.{u}} [HasDerivedCategory.{w'} Y.Modules]
    {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    [IsOpenImmersion g] [IsOpenImmersion p]

/-- Every open chart on which the complex is a graph line factors
through the locus, and conversely. -/
theorem opensRange_le_derivedGraphLineLocus_iff (H : IsPullback p q f g) :
    g.opensRange ≤ f.derivedGraphLineLocus n K ↔
      q.graphLineProperty.singleCore n (p.derivedRestrict.core.obj K) := by
  constructor
  · intro h
    choose U hu hU using fun t : T ↦
      (f.mem_derivedGraphLineLocus_iff n K).mp (h (show g t ∈ g.opensRange from ⟨t, rfl⟩))
    let V (t : T) := g ⁻¹ᵁ U t
    have hc : TopologicalSpace.IsOpenCover fun t ↦ (V t).ι.opensRange := by
      refine TopologicalSpace.IsOpenCover.of_forall_exists_mem fun t ↦ ⟨t, ?_⟩
      rw [Scheme.Opens.opensRange_ι]
      exact hu t
    let := fun t : T ↦ HasDerivedCategory.standard (q ⁻¹ᵁ V t).toScheme.Modules
    apply (q.singleCore_graphLineProperty_iff_of_isOpenCover_opensRange n _
      (fun t ↦ (isPullback_morphismRestrict q (V t)).flip) hc).mpr
    intro t
    let := HasDerivedCategory.standard (f ⁻¹ᵁ U t).toScheme.Modules
    have G := (isPullback_morphismRestrict q (V t)).flip.paste_horiz H
    have h' := (isPullback_morphismRestrict f (U t)).flip.singleCore_graphLineProperty_of_refinement
      (hU t) G (g ∣_ U t) (morphismRestrict_ι g (U t))
    exact ((q ∣_ V t).graphLineProperty.singleCore n).prop_of_iso
      (Core.isoMk ((derivedRestrictComp (q ⁻¹ᵁ V t).ι p _ rfl).app K.of).symm) h'
  · intro h s hs
    let := HasDerivedCategory.standard (f ⁻¹ᵁ g.opensRange).toScheme.Modules
    exact (f.mem_derivedGraphLineLocus_iff n K).mpr ⟨g.opensRange, hs,
      H.singleCore_graphLineProperty_of_refinement h
        (isPullback_morphismRestrict f g.opensRange).flip g.isoOpensRange.inv
        g.isoOpensRange_inv_comp⟩

/-- The order criterion for a specified open, in any model of the
derived category of its inverse image. -/
theorem le_derivedGraphLineLocus_iff (U : S.Opens)
    [HasDerivedCategory.{w'} (f ⁻¹ᵁ U).toScheme.Modules] :
    U ≤ f.derivedGraphLineLocus n K ↔
      (f ∣_ U).graphLineProperty.singleCore n ((f ⁻¹ᵁ U).ι.derivedRestrict.core.obj K) := by
  simpa only [Scheme.Opens.opensRange_ι] using
    f.opensRange_le_derivedGraphLineLocus_iff n K (isPullback_morphismRestrict f U).flip

variable (M : Core X.Modules)

/-- For a sheaf placed in any one degree, test on the ordinary pullback. -/
@[simp] theorem le_derivedGraphLineLocus_singleFunctor_iff (U : S.Opens) :
    U ≤ f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj M) ↔
      (f ∣_ U).graphLineProperty ((pullback (f ⁻¹ᵁ U).ι).core.obj M) := by
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  let j := (f ⁻¹ᵁ U).ι
  let a := ((Scheme.Modules.restrictFunctor j).mapDerivedCategorySingleFunctor n).app M.of ≪≫
    (singleFunctor _ n).mapIso ((restrictFunctorIsoPullback j).app M.of)
  rw [le_derivedGraphLineLocus_iff]
  exact (((f ∣_ U).graphLineProperty.singleCore n).prop_iff_of_iso (Core.isoMk a)).trans
    ((f ∣_ U).graphLineProperty.singleCore_singleFunctor_obj_iff n _)

/-- Replacing a complex by an isomorphic one does not change the open. -/
theorem derivedGraphLineLocus_congr {L : Core (DerivedCategory X.Modules)} (e : K.of ≅ L.of) :
    f.derivedGraphLineLocus n K = f.derivedGraphLineLocus n L := by
  refine eq_of_forall_le_iff fun U ↦ ?_
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  rw [le_derivedGraphLineLocus_iff, le_derivedGraphLineLocus_iff]
  exact ((f ∣_ U).graphLineProperty.singleCore n).prop_iff_of_iso
    (Core.isoMk ((f ⁻¹ᵁ U).ι.derivedRestrict.mapIso e))

/-- The locus commutes with restriction to any open chart of the base. -/
theorem derivedGraphLineLocus_derivedRestrict (H : IsPullback p q f g) :
    q.derivedGraphLineLocus n (p.derivedRestrict.core.obj K) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n K := by
  refine eq_of_forall_le_iff fun U ↦ ?_
  let := HasDerivedCategory.standard (q ⁻¹ᵁ U).toScheme.Modules
  have G := (isPullback_morphismRestrict q U).flip
  have hU : U ≤ g ⁻¹ᵁ f.derivedGraphLineLocus n K ↔
      (U.ι ≫ g).opensRange ≤ f.derivedGraphLineLocus n K := by
    rw [opensRange_comp, Scheme.Opens.opensRange_ι]
    exact Set.image_subset_iff.symm
  rw [hU, f.opensRange_le_derivedGraphLineLocus_iff n K (G.paste_horiz H)]
  rw [le_derivedGraphLineLocus_iff]
  exact ((q ∣_ U).graphLineProperty.singleCore n).prop_iff_of_iso
    (Core.isoMk ((derivedRestrictComp (q ⁻¹ᵁ U).ι p _ rfl).app K.of))

/-- The maximal open is all of the base exactly when there is a global presentation. -/
@[simp] theorem derivedGraphLineLocus_eq_top_iff :
    f.derivedGraphLineLocus n K = ⊤ ↔ f.graphLineProperty.singleCore n K := by
  have h := f.opensRange_le_derivedGraphLineLocus_iff n K (IsPullback.id_horiz f)
  rw [opensRange_of_isIso, top_le_iff] at h
  exact h.trans ((f.graphLineProperty.singleCore n).prop_iff_of_iso
    (Core.isoMk ((Scheme.derivedRestrictId X).app K.of)))

end AlgebraicGeometry.Scheme.Hom
