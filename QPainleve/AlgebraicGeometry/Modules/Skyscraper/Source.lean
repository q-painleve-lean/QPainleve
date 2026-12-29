/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Stalk
public import QPainleve.AlgebraicGeometry.Modules.Ext.Stalk
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.SingleSource
import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Basic

/-! # Morphisms from a closed point to a bounded-below complex -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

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

variable {K L : DerivedCategory X.Modules} (a i : ℤ) [K.IsGE a]
  (hK : ∀ j ∈ Set.Icc a i, ((homologyFunctor _ j).obj K).IsQuasicoherent)

/-- Derived maps from a closed point are maps from the residue field over
the local ring. Only the cohomology in degrees `a` through `i` needs to be quasi-coherent. -/
noncomputable def homFromSkyscraperResidueFieldAddEquiv :
    ((singleFunctor _ i).obj (skyscraperResidueField x) ⟶ K) ≃+
      ((singleFunctor _ i).obj
        (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        (linearStalkFunctor x).mapDerivedCategory.obj K) :=
  (AddEquiv.ofBijective (linearStalkFunctor x).mapDerivedCategory.mapAddHom
    (mapDerivedCategory_map_bijective_linearStalkFunctor_skyscraperResidueField hx a i hK)).trans
    (Linear.homCongr ℤ (derivedStalkSingleSkyscraperIso x i) (Iso.refl _)).toAddEquiv

@[simp]
theorem homFromSkyscraperResidueFieldAddEquiv_apply
    (f : (singleFunctor _ i).obj (skyscraperResidueField x) ⟶ K) :
    homFromSkyscraperResidueFieldAddEquiv hx a i hK f =
      (derivedStalkSingleSkyscraperIso x i).inv ≫
        (linearStalkFunctor x).mapDerivedCategory.map f := by
  unfold homFromSkyscraperResidueFieldAddEquiv
  exact Category.comp_id _

/-- Applying the derived stalk to the inverse comparison recovers the local
morphism after identifying the stalk of the skyscraper with the residue field. -/
@[simp]
theorem map_homFromSkyscraperResidueFieldAddEquiv_symm_apply
    (g : (singleFunctor _ i).obj
      (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
      (linearStalkFunctor x).mapDerivedCategory.obj K) :
    (linearStalkFunctor x).mapDerivedCategory.map
        ((homFromSkyscraperResidueFieldAddEquiv hx a i hK).symm g) =
      (derivedStalkSingleSkyscraperIso x i).hom ≫ g := by
  rw [← Iso.inv_comp_eq, ← homFromSkyscraperResidueFieldAddEquiv_apply hx a i hK,
    AddEquiv.apply_symm_apply]

/-- Compatibility with composition by any derived morphism of the targets. -/
@[reassoc]
theorem homFromSkyscraperResidueFieldAddEquiv_naturality (b : ℤ) [L.IsGE b]
    (hL : ∀ j ∈ Set.Icc b i, ((homologyFunctor _ j).obj L).IsQuasicoherent)
    (f : (singleFunctor _ i).obj (skyscraperResidueField x) ⟶ K) (g : K ⟶ L) :
    homFromSkyscraperResidueFieldAddEquiv hx a i hK f ≫
      (linearStalkFunctor x).mapDerivedCategory.map g =
        homFromSkyscraperResidueFieldAddEquiv hx b i hL (f ≫ g) := by
  rw [homFromSkyscraperResidueFieldAddEquiv_apply, homFromSkyscraperResidueFieldAddEquiv_apply,
    Functor.map_comp, Category.assoc]

private theorem subsingleton_hom_single_shift_iff {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (M : C) (Y : DerivedCategory C) (n : ℤ) :
    Subsingleton ((singleFunctor C 0).obj M ⟶ Y⟦n⟧) ↔
      Subsingleton ((singleFunctor C n).obj M ⟶ Y) := by
  let e := ((singleFunctors C).shiftIso n 0 n (add_zero n)).app M
  exact e.homFromEquiv.subsingleton_congr.symm.trans
    (shiftEquiv _ n).fullyFaithfulFunctor.homEquiv.subsingleton_congr.symm

include hx in
/-- Vanishing of maps from a closed point to a shift of the complex may
be checked on the local complex, with the shift on the target. -/
theorem subsingleton_hom_from_skyscraperResidueField_shift_iff (n : ℤ)
    (h : ∀ j ∈ Set.Icc a n, ((homologyFunctor _ j).obj K).IsQuasicoherent) :
    Subsingleton ((singleFunctor _ 0).obj (skyscraperResidueField x) ⟶ K⟦n⟧) ↔
      Subsingleton ((singleFunctor _ 0).obj
        (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        ((linearStalkFunctor x).mapDerivedCategory.obj K)⟦n⟧) := by
  rw [subsingleton_hom_single_shift_iff, subsingleton_hom_single_shift_iff]
  exact (homFromSkyscraperResidueFieldAddEquiv hx a n h).toEquiv.subsingleton_congr

end AlgebraicGeometry.Scheme.Modules
