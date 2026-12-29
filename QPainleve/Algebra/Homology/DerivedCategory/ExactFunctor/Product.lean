/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Additive

/-! # Finite products of exact functors evaluated on a derived object -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe v w

open CategoryTheory.NatTrans

namespace CategoryTheory.Limits.IsLimit

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} D]
    {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]

section Family

variable {ι : Type*} [Finite ι] {M : ι → C ⥤ D}
    [∀ i, (M i).Additive] [∀ i, PreservesFiniteLimits (M i)]
    [∀ i, PreservesFiniteColimits (M i)] {π : ∀ i, F ⟶ M i}
    (h : IsLimit (Fan.mk F π)) (X : DerivedCategory C)

/-- An exact functor presented as a finite product gives the biproduct of the
derived functors on every complex, via the given projections. -/
def mapDerivedCategoryFanIso :
    F.mapDerivedCategory.obj X ≅ ⨁ fun i ↦ (M i).mapDerivedCategory.obj X := by
  classical
  letI := Fintype.ofFinite ι
  let B := Bicone.ofLimitCone h
  let ρ (i : ι) : M i ⟶ F := B.ι i
  have hs : ∑ i, π i ≫ ρ i = 𝟙 F :=
    IsBilimit.total (biconeIsBilimitOfLimitConeOfIsLimit h)
  let b : Bicone (fun i ↦ (M i).mapDerivedCategory.obj X) :=
    { pt := F.mapDerivedCategory.obj X
      π := fun i ↦ (π i).mapDerivedCategory.app X
      ι := fun i ↦ (ρ i).mapDerivedCategory.app X
      ι_π := by
        intro i j
        rw [← comp_app, ← mapDerivedCategory_comp]
        by_cases hij : i = j
        · subst j
          simp [show ρ i ≫ π i = 𝟙 _ from bicone_ι_π_self B i]
        · simp [hij, show ρ i ≫ π j = 0 from bicone_ι_π_ne B hij] }
  refine biproduct.uniqueUpToIso _ (isBilimitOfTotal b ?_)
  simpa only [b, mapDerivedCategory_sum, mapDerivedCategory_comp, app_sum, comp_app,
    mapDerivedCategory_id, id_app] using congr_app (congrArg mapDerivedCategory hs) X

@[reassoc (attr := simp)] theorem mapDerivedCategoryFanIso_hom_π (i : ι) :
    (h.mapDerivedCategoryFanIso X).hom ≫ biproduct.π _ i = (π i).mapDerivedCategory.app X :=
  biproduct.lift_π _ _

@[reassoc (attr := simp)] theorem mapDerivedCategoryFanIso_hom_naturality
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    F.mapDerivedCategory.map f ≫ (h.mapDerivedCategoryFanIso Y).hom =
      (h.mapDerivedCategoryFanIso X).hom ≫
        biproduct.map (fun i ↦ (M i).mapDerivedCategory.map f) := by
  apply biproduct.hom_ext
  intro i
  simp

end Family

variable {G H : C ⥤ D} [G.Additive] [H.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {p : F ⟶ G} {q : F ⟶ H} (h : IsLimit (BinaryFan.mk p q)) (X : DerivedCategory C)

/-- Deriving both projections of a product of exact functors exhibits a binary biproduct. -/
def mapDerivedCategoryBinaryFanIso :
    F.mapDerivedCategory.obj X ≅ G.mapDerivedCategory.obj X ⊞ H.mapDerivedCategory.obj X := by
  let B := BinaryBicone.ofLimitCone h
  let i : G ⟶ F := B.inl
  let j : H ⟶ F := B.inr
  have hs : p ≫ i + q ≫ j = 𝟙 F :=
    IsBilimit.binary_total (binaryBiconeIsBilimitOfLimitConeOfIsLimit h)
  have ip : i ≫ p = 𝟙 _ := B.inl_fst
  have iq : i ≫ q = 0 := B.inl_snd
  have jp : j ≫ p = 0 := B.inr_fst
  have jq : j ≫ q = 𝟙 _ := B.inr_snd
  let b : BinaryBicone (G.mapDerivedCategory.obj X) (H.mapDerivedCategory.obj X) :=
    { pt := F.mapDerivedCategory.obj X
      fst := p.mapDerivedCategory.app X
      snd := q.mapDerivedCategory.app X
      inl := i.mapDerivedCategory.app X
      inr := j.mapDerivedCategory.app X
      inl_fst := by simpa using congr_app (congrArg mapDerivedCategory ip) X
      inl_snd := by simpa using congr_app (congrArg mapDerivedCategory iq) X
      inr_fst := by simpa using congr_app (congrArg mapDerivedCategory jp) X
      inr_snd := by simpa using congr_app (congrArg mapDerivedCategory jq) X }
  refine biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b ?_)
  simpa [b] using congr_app (congrArg mapDerivedCategory hs) X

@[reassoc (attr := simp)] theorem mapDerivedCategoryBinaryFanIso_hom_fst :
    (h.mapDerivedCategoryBinaryFanIso X).hom ≫ biprod.fst = p.mapDerivedCategory.app X :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)] theorem mapDerivedCategoryBinaryFanIso_hom_snd :
    (h.mapDerivedCategoryBinaryFanIso X).hom ≫ biprod.snd = q.mapDerivedCategory.app X :=
  biprod.lift_snd _ _

@[reassoc (attr := simp)] theorem mapDerivedCategoryBinaryFanIso_hom_naturality
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    F.mapDerivedCategory.map f ≫ (h.mapDerivedCategoryBinaryFanIso Y).hom =
      (h.mapDerivedCategoryBinaryFanIso X).hom ≫
        biprod.map (G.mapDerivedCategory.map f) (H.mapDerivedCategory.map f) := by
  apply biprod.hom_ext <;> simp

end CategoryTheory.Limits.IsLimit
