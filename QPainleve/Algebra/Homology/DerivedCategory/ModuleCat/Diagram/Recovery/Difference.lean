/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Product
public import QPainleve.Algebra.Category.ModuleCat.Functor.Product
import TauCeti.CategoryTheory.Triangulated.Triangle.Iso

/-!
# The gluing difference as a matrix of maps in the derived category

The concrete difference acts on the common vertex followed by the local
vertices. We swap these two blocks and negate the target identification
to express it with the local maps first and the negative diagonal last.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open ModuleCat

universe u v w

open CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Abelian C] [Ring R]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {ι : Type u} [Finite ι] {M : ι → C ⥤ ModuleCat.{u} R} {W : C ⥤ ModuleCat.{u} R}
    [∀ i, (M i).Additive] [∀ i, PreservesFiniteLimits (M i)]
    [∀ i, PreservesFiniteColimits (M i)] [W.Additive]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]

local notation "src" => Functor.prodFunctor W (piFunctor M)
local notation "tgt" => piFunctor (fun _ : ι ↦ W)
local notation "pr₁" => Functor.prodFunctorFst W (piFunctor M)
local notation "pr₂" => Functor.prodFunctorSnd W (piFunctor M)

variable (p : ∀ i, M i ⟶ W) (X : DerivedCategory C)

local notation "V" => fun i ↦ Functor.obj (Functor.mapDerivedCategory (M i)) X
local notation "T" => Functor.obj (Functor.mapDerivedCategory W) X
local notation "ρ" => fun i ↦ NatTrans.app (mapDerivedCategory (p i)) X

namespace DerivedCategory

/-- Identify the source of the derived gluing map by its block projections. -/
def gluingSourceIso :
    (src).mapDerivedCategory.obj X ≅ (⨁ (V)) ⊞ (T) :=
  (W.prodFunctorIsLimit (piFunctor M)).mapDerivedCategoryBinaryFanIso X ≪≫
    biprod.braiding _ _ ≪≫
    biprod.mapIso ((piFunctorIsLimit M).mapDerivedCategoryFanIso X) (Iso.refl _)

@[reassoc (attr := simp)] theorem gluingSourceIso_hom_snd :
    (X.gluingSourceIso (M := M) (W := W)).hom ≫ biprod.snd = (pr₁).mapDerivedCategory.app X := by
  simp [gluingSourceIso, biprod.braiding]

@[reassoc (attr := simp)] theorem gluingSourceIso_hom_fst_π (i : ι) :
    (X.gluingSourceIso (M := M) (W := W)).hom ≫ biprod.fst ≫ biproduct.π _ i =
      (pr₂).mapDerivedCategory.app X ≫ (piFunctorπ M i).mapDerivedCategory.app X := by
  simp [gluingSourceIso, biprod.braiding]

@[reassoc (attr := simp)] theorem gluingSourceIso_hom_naturality
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    (src).mapDerivedCategory.map f ≫ (Y.gluingSourceIso (M := M) (W := W)).hom =
      (X.gluingSourceIso (M := M) (W := W)).hom ≫
        biprod.map (biproduct.map (fun i ↦ (M i).mapDerivedCategory.map f))
          (W.mapDerivedCategory.map f) := by
  apply biprod.hom_ext
  · apply biproduct.hom_ext
    intro i
    simp
  · simp

/-- The matrix of the derived gluing difference, in the local-first convention. -/
theorem gluingSourceIso_hom_comp_desc (p : ∀ i, M i ⟶ W) :
    (X.gluingSourceIso (M := M) (W := W)).hom ≫
        biprod.desc (biproduct.map (fun i ↦ (p i).mapDerivedCategory.app X))
          (-biproduct.lift (fun _ : ι ↦ 𝟙 (T))) =
      (gluingDifference p).mapDerivedCategory.app X ≫
        (-((piFunctorIsLimit (fun _ : ι ↦ W)).mapDerivedCategoryFanIso X).hom) := by
  apply biproduct.hom_ext
  intro i
  have he := NatTrans.congr_app (congrArg mapDerivedCategory (gluingDifference_piFunctorπ p i)) X
  simp only [mapDerivedCategory_comp, mapDerivedCategory_sub, comp_app, app_sub] at he
  simp [biprod.desc_eq, Preadditive.comp_add, Preadditive.add_comp, he, sub_eq_add_neg, add_comm]

end DerivedCategory

namespace QPainleve

/-- Rewrite any fibre triangle for the natural gluing transformation as a
comparison triangle for the individual derived restriction maps. -/
theorem exists_comparison_of_gluingDifference
    {Γ : DerivedCategory (ModuleCat.{u} R)}
    {α : Γ ⟶ (src).mapDerivedCategory.obj X} {δ : (tgt).mapDerivedCategory.obj X ⟶ Γ⟦(1 : ℤ)⟧}
    (hT : Triangle.mk α ((gluingDifference p).mapDerivedCategory.app X) δ ∈ distTriang _) :
    ∃ (a : Γ ⟶ (⨁ (V)) ⊞ (T)) (b : (⨁ fun _ : ι ↦ (T)) ⟶ Γ⟦(1 : ℤ)⟧),
      Triangle.mk a (biprod.desc (biproduct.map (ρ))
        (-biproduct.lift (fun _ : ι ↦ 𝟙 (T)))) b ∈ distTriang _ := by
  let s := X.gluingSourceIso (M := M) (W := W)
  let t := (piFunctorIsLimit (fun _ : ι ↦ W)).mapDerivedCategoryFanIso X
  have : IsIso (-t.hom) := ⟨-t.inv, by simp, by simp⟩
  have ht := distinguished_mk_of_iso hT (Iso.refl _) s (asIso (-t.hom))
  simp only [Triangle.mk_mor₂, asIso_hom, ← gluingSourceIso_hom_comp_desc,
    s, t, Iso.inv_hom_id_assoc] at ht
  exact ⟨_, _, ht⟩

end QPainleve
