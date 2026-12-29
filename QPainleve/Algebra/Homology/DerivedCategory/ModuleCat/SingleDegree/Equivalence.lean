/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Basic

/-! # The category of perfect objects of fixed rank in one degree -/

public noncomputable section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace DerivedCategory

local notation "basePoint" X:arg =>
  LocallyDiscrete.mk (Opposite.op (Opposite.op (CommAlgCat.of X X)))

variable (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (j : ℤ) (r : ℕ)

open CategoryTheory.Limits

/-- Perfect objects whose derived fibres all have rank `r` in degree `j`
and vanish in the other degrees. -/
def singleDegreeProperty : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
  fun K ↦ IsPerfect R K ∧ K.singleDegreeHomologyRankLocus j r = Set.univ

/-- The two conditions defining the fixed-rank subcategory. -/
theorem singleDegreeProperty_def (K : DerivedCategory (ModuleCat.{u} R)) :
    singleDegreeProperty R j r K ↔
      IsPerfect R K ∧ K.singleDegreeHomologyRankLocus j r = Set.univ := Iff.rfl

/-- The single-degree condition of fixed rank is stable under every derived scalar extension. -/
theorem singleDegreeProperty.derivedExtendScalars {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
    {j : ℤ} {r : ℕ} {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : singleDegreeProperty R j r K) (f : R →+* S) :
    singleDegreeProperty S j r ((TauCeti.derivedExtendScalars f).obj K) := by
  refine ⟨hK.1.baseChange f _ (derivedExtendScalarsCounit f), ?_⟩
  rw [singleDegreeHomologyRankLocus_derivedExtendScalars, hK.2, Set.preimage_univ]

theorem singleDegreeProperty_iff (K : DerivedCategory (ModuleCat.{u} R)) :
    singleDegreeProperty R j r K ↔ ∃ M : ModuleCat.{u} R,
      (CommAlgCat.finiteProjectiveOfRank R r).prop (basePoint R) M ∧
      Nonempty (K ≅ (singleFunctor _ j).obj M) := by
  refine ⟨fun h ↦ (K.singleDegreeHomologyRankLocus_eq_univ_iff h.1 j r).mp h.2, ?_⟩
  rintro ⟨M, hM, ⟨e⟩⟩
  obtain ⟨⟨_, _⟩, _⟩ := CommAlgCat.finiteProjectiveOfRank_prop_iff.mp hM
  have hK := (ModuleCat.isPerfect_single M j).of_iso e.symm
  exact ⟨hK, (K.singleDegreeHomologyRankLocus_eq_univ_iff hK j r).mpr ⟨M, hM, ⟨e⟩⟩⟩

variable {R j} in
/-- At rank one, the surviving module is invertible. -/
theorem singleDegreeProperty_one_iff (K : DerivedCategory (ModuleCat.{u} R)) :
    singleDegreeProperty R j 1 K ↔ ∃ L : ModuleCat.{u} R, Module.Invertible R L ∧
      Nonempty (K ≅ (singleFunctor _ j).obj L) := by
  simpa only [CommAlgCat.finiteProjectiveOfRank_one_iff] using singleDegreeProperty_iff R j 1 K

instance : (singleDegreeProperty R j r).IsClosedUnderIsomorphisms where
  of_iso {K _} e h := ⟨h.1.of_iso e,
    (K.singleDegreeHomologyRankLocus_eq_of_iso e j r).symm.trans h.2⟩

theorem singleDegreeProperty_iff_homology (K : DerivedCategory (ModuleCat.{u} R)) :
    singleDegreeProperty R j r K ↔
      (∀ i, i ≠ j → IsZero ((homologyFunctor _ i).obj K)) ∧
        (CommAlgCat.finiteProjectiveOfRank R r).prop (basePoint R)
          ((homologyFunctor (ModuleCat.{u} R) j).obj K) := by
  erw [singleDegreeProperty_iff, exists_iso_singleFunctor_iff (C := ModuleCat.{u} R)]

local notation "D" => ObjectProperty.FullSubcategory (singleDegreeProperty R j r)
local notation "rankFibre" =>
  (fun M : ModuleCat R ↦
    Pseudofunctor.ObjectProperty.prop (CommAlgCat.finiteProjectiveOfRank R r) (basePoint R) M)
local notation "P" => ObjectProperty.FullSubcategory (rankFibre)

instance (K : D) : K.obj.IsGE j :=
  (isGE_iff _ _).mpr fun i hi ↦ ((singleDegreeProperty_iff_homology R j r _).mp K.property).1
    i hi.ne

instance (K : D) : K.obj.IsLE j :=
  (isLE_iff _ _).mpr fun i hi ↦ ((singleDegreeProperty_iff_homology R j r _).mp K.property).1
    i hi.ne'

/-- Recover the finite projective module by taking homology. -/
@[expose, simps! obj_obj map_hom]
def fixedRankHomology : D ⥤ P :=
  ObjectProperty.lift (rankFibre)
    ((singleDegreeProperty R j r).ι ⋙ homologyFunctor (ModuleCat R) j)
    fun K ↦ ((singleDegreeProperty_iff_homology R j r _).mp K.property).2

/-- Place a finite projective module of rank `r` in degree `j`. -/
@[expose, simps! obj_obj map_hom]
def fixedRankSingle : P ⥤ D :=
  (singleDegreeProperty R j r).lift
    (ObjectProperty.ι (rankFibre) ⋙ singleFunctor (ModuleCat R) j)
    fun M ↦ (singleDegreeProperty_iff R j r _).mpr ⟨M.obj, M.property, ⟨Iso.refl _⟩⟩

/-- The two constructions give an equivalence on all morphisms. -/
@[expose, simps functor inverse]
def fixedRankHomologyEquivalence : D ≌ P :=
  CategoryTheory.Equivalence.mk' (fixedRankHomology R j r) (fixedRankSingle R j r)
    (NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _ (isoSingleFunctorHomology K.obj j))
      fun {_ _} f ↦ ObjectProperty.hom_ext _ (isoSingleFunctorHomology_hom_naturality f.hom))
    (NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _
      ((singleFunctorCompHomologyFunctorIso _ j).app M.obj))
      fun {_ _} f ↦ ObjectProperty.hom_ext _
        ((singleFunctorCompHomologyFunctorIso _ j).hom.naturality f.hom))
    (fun K ↦ ObjectProperty.hom_ext _ (homologyFunctor_map_isoSingleFunctorHomology_hom K.obj j))

@[simp] theorem fixedRankHomologyEquivalence_unitIso_hom_app_hom (K : D) :
    ((fixedRankHomologyEquivalence R j r).unitIso.hom.app K).hom =
      (isoSingleFunctorHomology K.obj j).hom := by rfl

@[simp] theorem fixedRankHomologyEquivalence_unitIso_inv_app_hom (K : D) :
    ((fixedRankHomologyEquivalence R j r).unitIso.inv.app K).hom =
      (isoSingleFunctorHomology K.obj j).inv := by rfl

@[simp] theorem fixedRankHomologyEquivalence_counitIso_hom_app_hom (M : P) :
    ((fixedRankHomologyEquivalence R j r).counitIso.hom.app M).hom =
      (singleFunctorCompHomologyFunctorIso _ j).hom.app M.obj := by rfl

@[simp] theorem fixedRankHomologyEquivalence_counitIso_inv_app_hom (M : P) :
    ((fixedRankHomologyEquivalence R j r).counitIso.inv.app M).hom =
      (singleFunctorCompHomologyFunctorIso _ j).inv.app M.obj := by rfl

end DerivedCategory
