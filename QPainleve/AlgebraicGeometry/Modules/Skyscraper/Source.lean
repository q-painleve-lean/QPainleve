/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Stalk
public import QPainleve.AlgebraicGeometry.Modules.Ext.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Bounded
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.SingleSource
import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Basic

/-! # Morphisms from a closed point to a bounded-below complex -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
  TauCeti.AlgebraicGeometry.Coherent

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
  {x : X} [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))]

/-- Taking the derived stalk identifies the point in any degree with
the residue field placed in the same degree. -/
noncomputable def derivedStalkSingleSkyscraperIso (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] (i : ℤ) :
    (linearStalkFunctor x).mapDerivedCategory.obj
      ((singleFunctor _ i).obj (skyscraperResidueField x)) ≅
    (singleFunctor _ i).obj
      (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) :=
  ((linearStalkFunctor x).mapDerivedCategorySingleFunctor i).app _ ≪≫
    (singleFunctor _ i).mapIso (skyscraperResidueFieldStalkLinearEquiv x).toModuleIso

@[simp]
theorem derivedStalkSingleSkyscraperIso_hom (i : ℤ) :
    (derivedStalkSingleSkyscraperIso x i).hom =
      ((linearStalkFunctor x).mapDerivedCategorySingleFunctor i).hom.app _ ≫
        (singleFunctor _ i).map (skyscraperResidueFieldStalkLinearEquiv x).toModuleIso.hom := by
  unfold derivedStalkSingleSkyscraperIso
  rfl

@[simp]
theorem derivedStalkSingleSkyscraperIso_inv (i : ℤ) :
    (derivedStalkSingleSkyscraperIso x i).inv =
      (singleFunctor _ i).map (skyscraperResidueFieldStalkLinearEquiv x).toModuleIso.inv ≫
        ((linearStalkFunctor x).mapDerivedCategorySingleFunctor i).inv.app _ := by
  unfold derivedStalkSingleSkyscraperIso
  rfl

variable [IsLocallyNoetherian X] (hx : IsClosed ({x} : Set X))

/-- The derived stalk computes maps from a finite-type quasi-coherent module
in degree `i` when every point of its support specializes to `x`. Only the
target cohomology in the common range needs to be quasi-coherent. -/
theorem mapDerivedCategory_map_bijective_linearStalkFunctor_of_specializes
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (h : ∀ q ∈ M.stalkSupport, q ⤳ x)
    {K : DerivedCategory X.Modules} (a i : ℤ) [K.IsGE a]
    (hK : ∀ j ∈ Set.Icc a i, ((homologyFunctor _ j).obj K).IsQuasicoherent) :
    Function.Bijective ((linearStalkFunctor x).mapDerivedCategory.map :
      ((singleFunctor _ i).obj M ⟶ K) → _) := by
  apply (linearStalkFunctor x).mapDerivedCategory_map_bijective_singleFunctor_of_isGE.{u, u}
    _ a i
  intro j hj n
  have := hK j hj
  exact mapExt_linearStalkFunctor_bijective_of_specializes x M _ h n

include hx in
/-- The stalk functor is bijective on morphisms from a closed point in any
degree to a bounded-below complex with quasi-coherent cohomology in the common range. -/
theorem mapDerivedCategory_map_bijective_linearStalkFunctor_skyscraperResidueField
    {K : DerivedCategory X.Modules} (a i : ℤ) [K.IsGE a]
    (hK : ∀ j ∈ Set.Icc a i, ((homologyFunctor _ j).obj K).IsQuasicoherent) :
    Function.Bijective ((linearStalkFunctor x).mapDerivedCategory.map :
      ((singleFunctor _ i).obj (skyscraperResidueField x) ⟶ K) → _) := by
  have := isFiniteType_skyscraperResidueField hx
  refine mapDerivedCategory_map_bijective_linearStalkFunctor_of_specializes _ ?_ a i hK
  rw [stalkSupport_skyscraperResidueField, hx.closure_eq]
  simp [specializes_refl]

variable {K L : DerivedCategory X.Modules} (hK : DQCohPlus X K)

/-- Derived maps from a closed point are maps from the residue field over
the local ring. The target need not be bounded above. -/
noncomputable def homFromSkyscraperResidueFieldAddEquiv (i : ℤ) :
    ((singleFunctor _ i).obj (skyscraperResidueField x) ⟶ K) ≃+
      ((singleFunctor _ i).obj
        (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        (linearStalkFunctor x).mapDerivedCategory.obj K) :=
  (AddEquiv.ofBijective (linearStalkFunctor x).mapDerivedCategory.mapAddHom
    (by
      obtain ⟨h, a, ha⟩ := DQCohPlus.mem_iff.mp hK
      exact mapDerivedCategory_map_bijective_linearStalkFunctor_skyscraperResidueField hx a i
        fun j _ ↦ DQCoh.mem_iff.mp h j)).trans
    (Linear.homCongr ℤ (derivedStalkSingleSkyscraperIso x i) (Iso.refl _)).toAddEquiv

@[simp]
theorem homFromSkyscraperResidueFieldAddEquiv_apply (i : ℤ)
    (f : (singleFunctor _ i).obj (skyscraperResidueField x) ⟶ K) :
    homFromSkyscraperResidueFieldAddEquiv hx hK i f =
      (derivedStalkSingleSkyscraperIso x i).inv ≫
        (linearStalkFunctor x).mapDerivedCategory.map f := by
  unfold homFromSkyscraperResidueFieldAddEquiv
  exact Category.comp_id _

/-- Applying the derived stalk to the inverse comparison recovers the local
morphism after identifying the stalk of the skyscraper with the residue field. -/
@[simp]
theorem map_homFromSkyscraperResidueFieldAddEquiv_symm_apply (i : ℤ)
    (g : (singleFunctor _ i).obj
      (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
      (linearStalkFunctor x).mapDerivedCategory.obj K) :
    (linearStalkFunctor x).mapDerivedCategory.map
        ((homFromSkyscraperResidueFieldAddEquiv hx hK i).symm g) =
      (derivedStalkSingleSkyscraperIso x i).hom ≫ g := by
  rw [← Iso.inv_comp_eq, ← homFromSkyscraperResidueFieldAddEquiv_apply hx hK,
    AddEquiv.apply_symm_apply]

/-- Compatibility with composition by any derived morphism of the targets. -/
@[reassoc]
theorem homFromSkyscraperResidueFieldAddEquiv_naturality (hL : DQCohPlus X L) (i : ℤ)
    (f : (singleFunctor _ i).obj (skyscraperResidueField x) ⟶ K) (g : K ⟶ L) :
    homFromSkyscraperResidueFieldAddEquiv hx hK i f ≫
      (linearStalkFunctor x).mapDerivedCategory.map g =
        homFromSkyscraperResidueFieldAddEquiv hx hL i (f ≫ g) := by
  rw [homFromSkyscraperResidueFieldAddEquiv_apply, homFromSkyscraperResidueFieldAddEquiv_apply,
    Functor.map_comp, Category.assoc]

include hx hK in
/-- Vanishing of maps from a closed point to a shift of the complex may
be checked on the local complex, with the shift on the target. -/
theorem subsingleton_hom_from_skyscraperResidueField_shift_iff (n : ℤ) :
    Subsingleton ((singleFunctor _ 0).obj (skyscraperResidueField x) ⟶ K⟦n⟧) ↔
      Subsingleton ((singleFunctor _ 0).obj
        (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        ((linearStalkFunctor x).mapDerivedCategory.obj K)⟦n⟧) := by
  have hn := ((DQCohPlus X).prop_shift_iff_of_isStableUnderShift K n).mpr hK
  exact (homFromSkyscraperResidueFieldAddEquiv hx hn 0).toEquiv.subsingleton_congr.trans
    (((linearStalkFunctor x).mapDerivedCategory.commShiftIso n).app K).homToEquiv.subsingleton_congr

end AlgebraicGeometry.Scheme.Modules
