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
  let ρ (i : ι) : M i ⟶ F :=
    Fan.IsLimit.lift h fun j ↦ if e : i = j then eqToHom (congrArg M e) else 0
  have he (i : ι) : ρ i ≫ π i = 𝟙 _ := by
    simpa using Fan.IsLimit.fac h
      (fun j ↦ if e : i = j then eqToHom (congrArg M e) else 0) i
  have hz (i j : ι) (hij : i ≠ j) : ρ i ≫ π j = 0 := by
    simpa [hij] using Fan.IsLimit.fac h
      (fun j ↦ if e : i = j then eqToHom (congrArg M e) else 0) j
  have hs : ∑ i, π i ≫ ρ i = 𝟙 F := by
    apply Fan.IsLimit.hom_ext h
    intro j
    change (∑ i, π i ≫ ρ i) ≫ π j = 𝟙 F ≫ π j
    rw [Preadditive.sum_comp, Finset.sum_eq_single j]
    · simp [he]
    · exact fun i _ hij ↦ by rw [Category.assoc, hz i j hij, comp_zero]
    · simp
  refine ⟨biproduct.lift (fun i ↦ (π i).mapDerivedCategory.app X),
    biproduct.desc (fun i ↦ (ρ i).mapDerivedCategory.app X), ?_, ?_⟩
  · rw [biproduct.lift_desc]
    simpa only [mapDerivedCategory_sum, mapDerivedCategory_comp, app_sum, comp_app,
      mapDerivedCategory_id, id_app] using congr_app (congrArg mapDerivedCategory hs) X
  · apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π,
      ← comp_app, ← mapDerivedCategory_comp, Category.comp_id]
    by_cases hij : i = j
    · subst j
      simp [he]
    · simp [hz i j hij, biproduct.ι_π_ne _ hij]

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
  let i : G ⟶ F := BinaryFan.IsLimit.lift h (𝟙 G) 0
  let j : H ⟶ F := BinaryFan.IsLimit.lift h 0 (𝟙 H)
  have ip : i ≫ p = 𝟙 _ := BinaryFan.IsLimit.lift_fst h _ _
  have iq : i ≫ q = 0 := BinaryFan.IsLimit.lift_snd h _ _
  have jp : j ≫ p = 0 := BinaryFan.IsLimit.lift_fst h _ _
  have jq : j ≫ q = 𝟙 _ := BinaryFan.IsLimit.lift_snd h _ _
  have hs : p ≫ i + q ≫ j = 𝟙 F := by
    apply BinaryFan.IsLimit.hom_ext h
    · change _ ≫ p = 𝟙 F ≫ p
      simp [Preadditive.add_comp, ip, jp]
    · change _ ≫ q = 𝟙 F ≫ q
      simp [Preadditive.add_comp, iq, jq]
  refine ⟨biprod.lift (p.mapDerivedCategory.app X) (q.mapDerivedCategory.app X),
    biprod.desc (i.mapDerivedCategory.app X) (j.mapDerivedCategory.app X), ?_, ?_⟩
  · rw [biprod.lift_desc]
    simpa using congr_app (congrArg mapDerivedCategory hs) X
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc,
        biprod.lift_fst, biprod.lift_snd, Category.comp_id, ← comp_app,
        ← mapDerivedCategory_comp] <;> simp [ip, iq, jp, jq]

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
