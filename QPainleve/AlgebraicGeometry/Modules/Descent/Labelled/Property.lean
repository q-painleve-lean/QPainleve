/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Restriction

/-! # Effective descent of local conditions on labelled modules

Only the local labels have to be quasicoherent. The descended structure
satisfies the global property by detection on the given realization.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Mod.Labelled
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I G : Type*} {A : Y.Modules} [MonObj A] {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    {Δ : qcohPseudofunctor.DescentData f} {W : QuasicoherentSheaf Y}
    (u : (qcohPseudofunctor.toDescentData f).obj W ≅ Δ)

local notation "E[" l "]" => qcohPullbackIsoOfToDescentDataIso u l
local notation "F[" l "]" =>
  Functor.mapLabelled (pullback (f l)) (I := I) (G := G) ⋙ Labelled.restrict (a l)

local notation "S" => OnObject I G A (ObjectProperty.FullSubcategory.obj W : Y.Modules)

variable [∀ l, IsIso (a l)] [∀ l, Flat (f l)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    (P : ObjectProperty (Labelled I G A)) (Q : ∀ l, ObjectProperty (Labelled I G (B l)))
    (detect : ∀ X : OnObject I G A (W.obj : Y.Modules),
      (∀ l, Q l (restrictDescentStructure a u X l).labelled) → P X.labelled)

include hf detect in
/-- A compatible family satisfying a local condition descends uniquely when
the condition is detected on restrictions and each local step is quasicoherent. -/
theorem hasDescentStructure_iff_existsUnique_of_property (Z : LocalStructures I G B Δ)
    (hZ : ∀ l, Q l (Z l).labelled)
    (hq : ∀ l i n, ((Z l).2 i n : (T l).Modules).IsQuasicoherent) :
    HasDescentStructure a Z ↔ ∃! X : S, P X.labelled ∧ Z = restrictDescentStructure a u X := by
  constructor
  · intro h
    obtain ⟨X, ⟨_, rfl⟩, _⟩ := (hasDescentStructure_iff_existsUnique a u Z hf hq).mp h
    exact ⟨X, ⟨detect X hZ, rfl⟩, fun _ ht ↦ restrictDescentStructure_injective a u hf ht.2.symm⟩
  · rintro ⟨X, ⟨_, rfl⟩, _⟩
    exact hasDescentStructure_restrict a u X

include hf detect in
/-- In a prescribed realization, compatible structures lift the ambient
identifications uniquely to the full subgroupoids. -/
theorem hasDescentStructure_iff_full_lifts
    (pres : ∀ l (M : P.FullSubcategory), Q l ((F[l]).obj M.obj))
    (Z : LocalStructures I G B Δ) (hZ : ∀ l, Q l (Z l).labelled)
    (hq : ∀ l i n, ((Z l).2 i n : (T l).Modules).IsQuasicoherent) :
    HasDescentStructure a Z ↔ ∃! X : S, ∃ hX : P X.labelled, ∀ l,
      ∃! t : (⟨(Z l).labelled, hZ l⟩ : (Q l).FullSubcategory) ⟶
        ((Q l).lift (P.ι ⋙ F[l]) (pres l)).obj ⟨X.labelled, hX⟩,
          t.hom.iso.hom.hom = (E[l]).inv := by
  refine (hasDescentStructure_iff_existsUnique_of_property a u hf P Q detect Z hZ hq).trans ?_
  apply existsUnique_congr
  intro X
  rw [← exists_prop]
  exact exists_congr fun hX ↦ eq_restrictDescentStructure_iff_full_lifts a u X Z Q P pres hX hZ

include hf in
/-- Effective descent for labelled structures whose property is detected on every
realization. The ambient sheaf exists and the labelled structure and lifts on
this realization are unique. -/
theorem HasDescentStructure.effective_of_property
    (pres : ∀ l (M : P.FullSubcategory), Q l ((F[l]).obj M.obj))
    (Z : LocalStructures I G B Δ) (hZ : ∀ l, Q l (Z l).labelled)
    (hq : ∀ l i n, ((Z l).2 i n : (T l).Modules).IsQuasicoherent)
    (h : HasDescentStructure a Z)
    (detect : ∀ (M : QuasicoherentSheaf Y) (v : (qcohPseudofunctor.toDescentData f).obj M ≅ Δ)
      (X : OnObject I G A (M.obj : Y.Modules)),
      (∀ l, Q l (restrictDescentStructure a v X l).labelled) → P X.labelled) :
    ∃ (M : QuasicoherentSheaf Y) (v : (qcohPseudofunctor.toDescentData f).obj M ≅ Δ),
      ∃! X : OnObject I G A (M.obj : Y.Modules), ∃ hX : P X.labelled, ∀ l,
        ∃! t : (⟨(Z l).labelled, hZ l⟩ : (Q l).FullSubcategory) ⟶
          ((Q l).lift (P.ι ⋙ F[l]) (pres l)).obj ⟨X.labelled, hX⟩,
            t.hom.iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso v l).inv := by
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor f hf
  let v := (qcohPseudofunctor.toDescentData f).objObjPreimageIso Δ
  exact ⟨_, v, (hasDescentStructure_iff_full_lifts a v hf P Q (detect _ v)
    pres Z hZ hq).mp h⟩

include hf in
/-- Obtain effective lifts in the full subcategories,
identifying their sources with the given local objects. -/
theorem HasDescentStructure.effective_lifts
    [∀ i, (Q i).IsClosedUnderIsomorphisms]
    (pres : ∀ i (M : P.FullSubcategory), Q i
      (((pullback (f i)).mapLabelled ⋙ Labelled.restrict (a i)).obj M.obj))
    (Z : LocalStructures I G B Δ)
    (W : ∀ i, (Q i).FullSubcategory) (hW : ∀ i, (Z i).labelled = (W i).obj)
    (hs : ∀ i l k, ((W i).obj.step l k : (T i).Modules).IsQuasicoherent)
    (h : HasDescentStructure a Z)
    (detect : ∀ M : Labelled I G A, M.W.X.IsQuasicoherent →
      (∀ i, Q i (((pullback (f i)).mapLabelled ⋙ Labelled.restrict (a i)).obj M)) → P M) :
    ∃ (M : P.FullSubcategory) (hM : M.obj.W.X.IsQuasicoherent)
      (e : (qcohPseudofunctor.toDescentData f).obj ⟨M.obj.W.X, hM⟩ ≅ Δ)
      (t : ∀ i, W i ⟶ ((Q i).lift (P.ι ⋙
        ((pullback (f i)).mapLabelled ⋙ Labelled.restrict (a i))) (pres i)).obj M),
        ∀ i, (t i).hom.iso.hom.hom = eqToHom (congrArg (fun N ↦ N.W.X) (hW i)).symm ≫
          (qcohPullbackIsoOfToDescentDataIso e i).inv := by
  have hs' (i : J) : ∀ l k, ((Z i).2 l k : (T i).Modules).IsQuasicoherent := by
    change ∀ l k, ((Z i).labelled.step l k : (T i).Modules).IsQuasicoherent
    rw [hW i]
    exact hs i
  obtain ⟨M, e, X, ⟨hP, t⟩, _⟩ :=
    HasDescentStructure.effective_of_property a hf P Q pres Z
      (fun i ↦ (hW i).symm ▸ (W i).property) hs' h
      (fun M e X hX ↦ detect X.labelled M.property
        ((forall_mapLabelled_iff_restrictDescentStructure a e X Q).mpr hX))
  choose t ht using fun i ↦ (t i).exists
  refine ⟨⟨X.labelled, hP⟩, M.property, e,
    fun i ↦ ObjectProperty.homMk (eqToHom (hW i).symm ≫ (t i).hom), fun i ↦ ?_⟩
  let V := Mod.Labelled.forget (I := I) (G := G) ⋙ Mod.forget (B i)
  change V.map (eqToHom _ ≫ (t i).hom) = _
  erw [V.map_comp, eqToHom_map]
  exact congrArg (eqToHom (congrArg (fun N ↦ N.W.X) (hW i)).symm ≫ ·) (ht i)

variable (loc : ∀ X : OnObject I G A (W.obj : Y.Modules),
      P X.labelled ↔ ∀ l, Q l (restrictDescentStructure a u X l).labelled)
    (quasi : ∀ l (Z : OnObject I G (B l) (descentComponent Δ l)), Q l Z.labelled →
      ∀ i n, (Z.2 i n : (T l).Modules).IsQuasicoherent)

include hf loc quasi

/-- Restriction is a bijection for any local property implying
quasicoherence of the labels on the cover. -/
def descentStructureEquiv :
    {X : S // P X.labelled} ≃
      {Z : LocalStructures I G B Δ // (∀ l, Q l (Z l).labelled) ∧ HasDescentStructure a Z} := by
  refine Equiv.ofBijective (fun X ↦ ⟨restrictDescentStructure a u X.val,
    (loc X.val).mp X.property, hasDescentStructure_restrict a u X.val⟩) ⟨?_, ?_⟩
  · intro X X' h
    exact Subtype.ext (restrictDescentStructure_injective a u hf (congrArg Subtype.val h))
  · rintro ⟨Z, hZ, h⟩
    obtain ⟨X, ⟨hX, he⟩, _⟩ := (hasDescentStructure_iff_existsUnique_of_property a u hf P Q
      (fun X ↦ (loc X).mpr) Z hZ (fun l ↦ quasi l (Z l) (hZ l))).mp h
    exact ⟨⟨X, hX⟩, Subtype.ext he.symm⟩

local notation "Φ" => descentStructureEquiv a u hf P Q loc quasi

@[simp] theorem descentStructureEquiv_apply (X : {X : S // P X.labelled}) :
    (Φ X).val = restrictDescentStructure a u X.val := by rfl

@[simp] theorem restrictDescentStructure_descentStructureEquiv_symm
    (Z : {Z : LocalStructures I G B Δ //
      (∀ l, Q l (Z l).labelled) ∧ HasDescentStructure a Z}) :
    restrictDescentStructure a u ((Φ).symm Z).val = Z.val :=
  congrArg Subtype.val ((Φ).apply_symm_apply Z)

end AlgebraicGeometry.Scheme.Modules
