/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Single
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
import QPainleve.Algebra.Homology.DerivedCategory.BoundedTerms
public import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality

/-!
# Testing preservation of perfect complexes on the structure sheaf

For a closed immersion it suffices to test the direct image of the
structure sheaf. A perfect complex is built locally from finite free
modules. Opens of the source come from opens of the target and total
direct image commutes with restriction, so the test applies on each
of these opens. Off the image, the total direct image vanishes.
-/

public section

open CategoryTheory DerivedCategory Limits

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} Y.Modules] (i : Y ⟶ X)

private theorem isPerfect_totalDirectImage_free
    (h : isPerfect X (i.totalDirectImage.obj
      ((singleFunctor Y.Modules 0).obj (SheafOfModules.unit Y.ringCatSheaf))))
    (I : Type u) [Finite I] :
    isPerfect X (i.totalDirectImage.obj
      ((singleFunctor Y.Modules 0).obj (SheafOfModules.free I))) := by
  let F := singleFunctor Y.Modules 0 ⋙ i.totalDirectImage
  let A : I → Y.Modules := fun _ ↦ SheafOfModules.unit Y.ringCatSheaf
  let B : I → DerivedCategory X.Modules := fun j ↦ F.obj (A j)
  exact (isPerfect X).prop_of_iso
    ((biproduct.isoProduct B).symm ≪≫ biproduct.isoCoproduct B ≪≫ (PreservesCoproduct.iso F A).symm)
    ((isPerfect X).prop_product fun _ ↦ h)

private theorem isPerfect_totalDirectImage_of_free_terms
    (h : isPerfect X (i.totalDirectImage.obj
      ((singleFunctor Y.Modules 0).obj (SheafOfModules.unit Y.ringCatSheaf))))
    {P : CochainComplex Y.Modules ℤ} (hb : CochainComplex.bounded _ P)
    (hf : ∀ n : ℤ, ∃ I : Type u, Finite I ∧ Nonempty (P.X n ≅ SheafOfModules.free I)) :
    isPerfect X (i.totalDirectImage.obj (Q.obj P)) := by
  apply ((isPerfect X).inverseImage i.totalDirectImage).prop_Q_obj_of_bounded hb
  intro n
  obtain ⟨I, _, ⟨e⟩⟩ := hf n
  exact (isPerfect X).prop_of_iso
    ((singleFunctor Y.Modules 0 ⋙ i.totalDirectImage).mapIso e.symm)
    (isPerfect_totalDirectImage_free i h I)

private theorem exists_free_model_on_open {E : DerivedCategory Y.Modules}
    (h : isPerfect Y E) (y : Y) :
    ∃ V : Y.Opens, y ∈ V ∧ ∃ P : CochainComplex V.toScheme.Modules ℤ,
      CochainComplex.bounded _ P ∧
        (∀ n : ℤ, ∃ I : Type u, Finite I ∧ Nonempty (P.X n ≅ SheafOfModules.free I)) ∧
        letI := HasDerivedCategory.standard V.toScheme.Modules
        Nonempty (Q.obj P ≅ V.ι.derivedRestrict.obj E) := by
  obtain ⟨Z, j, _, hy, P, hb, hf, ⟨e⟩⟩ := (isPerfect_iff_exists_free E).mp h y
  let := HasDerivedCategory.standard Z.Modules
  let := HasDerivedCategory.standard j.opensRange.toScheme.Modules
  let g := j.isoOpensRange.inv
  refine ⟨j.opensRange, hy, _,
    (restrictFunctor g).bounded_mapHomologicalComplex hb, ?_,
    ⟨Hom.restrictIsoDerivedRestrict j g _ j.isoOpensRange_inv_comp e⟩⟩
  intro n
  obtain ⟨I, hI, ⟨a⟩⟩ := hf n
  exact ⟨I, hI, ⟨(restrictFunctor g).mapIso a ≪≫ restrictFreeIso g I⟩⟩

private theorem isPerfect_totalDirectImage_unit_restrict
    (h : isPerfect X (i.totalDirectImage.obj
      ((singleFunctor Y.Modules 0).obj (SheafOfModules.unit Y.ringCatSheaf))))
    (U : X.Opens) [HasDerivedCategory U.toScheme.Modules]
    [HasDerivedCategory (i ⁻¹ᵁ U).toScheme.Modules] :
    isPerfect U ((i ∣_ U).totalDirectImage.obj
      ((singleFunctor (i ⁻¹ᵁ U).toScheme.Modules 0).obj
        (SheafOfModules.unit (i ⁻¹ᵁ U).toScheme.ringCatSheaf))) := by
  let j := (i ⁻¹ᵁ U).ι
  let e := ((restrictFunctor j).mapDerivedCategorySingleFunctor 0).app
    (SheafOfModules.unit Y.ringCatSheaf)
  exact (isPerfect U).prop_of_iso
    ((i.restrictTotalDirectImageIso U).app _ ≪≫ (i ∣_ U).totalDirectImage.mapIso
      (e ≪≫ (singleFunctor _ 0).mapIso (restrictUnitIso j)))
    (isPerfect_derivedRestrict _ h)

/-- For a morphism inducing a closed embedding of topological spaces,
perfection of the total direct image of the structure sheaf suffices
for preservation of all perfect complexes. -/
theorem isPerfect_totalDirectImage_of_unit
    (hi : Topology.IsClosedEmbedding i)
    (h : isPerfect X (i.totalDirectImage.obj
      ((singleFunctor Y.Modules 0).obj (SheafOfModules.unit Y.ringCatSheaf))))
    {E : DerivedCategory Y.Modules} (hE : isPerfect Y E) :
    isPerfect X (i.totalDirectImage.obj E) := by
  apply isPerfect_of_locally_derivedRestrict
  intro x
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨V, hy, hv⟩ := exists_free_model_on_open hE y
    obtain ⟨U, hU, he⟩ := hi.isInducing.isOpen_iff.mp V.isOpen
    let W : X.Opens := ⟨U, hU⟩
    have hW : i ⁻¹ᵁ W = V := TopologicalSpace.Opens.ext he
    subst V
    let := HasDerivedCategory.standard W.toScheme.Modules
    let := HasDerivedCategory.standard (i ⁻¹ᵁ W).toScheme.Modules
    obtain ⟨P, hb, hf, ⟨e⟩⟩ := hv
    refine ⟨_, W.ι, inferInstance, by rwa [Opens.opensRange_ι], ?_⟩
    exact (isPerfect W).prop_of_iso
      ((i ∣_ W).totalDirectImage.mapIso e ≪≫ (i.restrictTotalDirectImageIso W).symm.app E)
      (isPerfect_totalDirectImage_of_free_terms _
        (isPerfect_totalDirectImage_unit_restrict i h W) hb hf)
  · let U : X.Opens := ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩
    have : IsEmpty (i ⁻¹ᵁ U).toScheme := ⟨fun y ↦ y.property ⟨y.val, rfl⟩⟩
    let := HasDerivedCategory.standard U.toScheme.Modules
    let := HasDerivedCategory.standard (i ⁻¹ᵁ U).toScheme.Modules
    refine ⟨_, U.ι, inferInstance, by rw [Opens.opensRange_ι]; exact hx, ?_⟩
    exact (isPerfect U).prop_of_iso ((i.restrictTotalDirectImageIso U).symm.app E)
      ((isPerfect U).prop_of_isZero ((i ∣_ U).totalDirectImage.map_isZero
        (isZero_derivedCategory_of_isEmpty _)))

/-- For a closed immersion the total direct image preserves perfect
complexes precisely when the ordinary pushforward of the structure
sheaf is perfect. -/
theorem isPerfect_totalDirectImage_iff [IsClosedImmersion i] :
    (∀ E : DerivedCategory Y.Modules, isPerfect Y E → isPerfect X (i.totalDirectImage.obj E)) ↔
      isPerfect X ((singleFunctor X.Modules 0).obj
        ((pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf))) := by
  let e := (pushforward i).rightDerivedFunctorIsoMapDerivedCategory.app
    ((singleFunctor Y.Modules 0).obj (SheafOfModules.unit Y.ringCatSheaf)) ≪≫
    ((pushforward i).mapDerivedCategorySingleFunctor 0).app (SheafOfModules.unit Y.ringCatSheaf)
  constructor
  · intro h
    exact (isPerfect X).prop_of_iso e
      (h _ (isPerfect_singleFunctor_obj (isFiniteLocallyFree Y).prop_unit 0))
  · intro h E hE
    exact isPerfect_totalDirectImage_of_unit i i.isClosedEmbedding
      ((isPerfect X).prop_of_iso e.symm h) hE

end AlgebraicGeometry.Scheme.Modules
