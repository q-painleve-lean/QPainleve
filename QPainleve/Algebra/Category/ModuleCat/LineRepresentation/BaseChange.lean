/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.Functor
public import QPainleve.Algebra.Category.ModuleCat.Pushout
public import QPainleve.RingTheory.TensorProduct.Character
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Base change of line representations

On a module invertible over the base, the annihilator commutes with
arbitrary base change. Indeed, the extended ideal still annihilates the
extended module, and a character of an algebra over the new base is
determined as soon as its kernel contains the ideal of a section.
-/

public noncomputable section

open CategoryTheory TauCeti Algebra.IsPushout

universe u

namespace ModuleCat

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [hpo : Algebra.IsPushout R A S B]

local notation "F" => restrictScalars (algebraMap R A)
local notation "F'" => restrictScalars (algebraMap S B)
local notation "P" => extendScalars (algebraMap R S)
local notation "Q" => extendScalars (algebraMap A B)

/-- A module invertible over the base remains so after changing the base,
even if it is not flat over the algebra acting on it. -/
theorem invertible_restrictScalars_extendScalars (M : ModuleCat.{u} A)
    (h : Module.Invertible R ((F).obj M)) :
    Module.Invertible S ((F').obj ((Q).obj M)) :=
  Module.Invertible.congr (M := (P).obj ((F).obj M))
    ((restrictExtendPushoutIso R A S B).app M).toLinearEquiv

/-- The character recovered from the action after base change is the pullback
of the character of the original action. -/
theorem lineCharacter_extendScalars (M : ModuleCat.{u} A)
    (h : Module.Invertible R ((F).obj M)) :
    lineCharacter S ((Q).obj M) (invertible_restrictScalars_extendScalars R A S B M h) =
      baseChangeCharacter S B (lineCharacter R M h) := by
  let χ := baseChangeCharacter S B (lineCharacter R M h)
  let ψ := lineCharacter S ((Q).obj M) (invertible_restrictScalars_extendScalars R A S B M h)
  have he : RingHom.ker χ.toRingHom ≤ RingHom.ker ψ.toRingHom := by
    rw [ker_lineCharacter, ker_baseChangeCharacter, ker_lineCharacter,
      (extendScalarsAlgebraMapIso (S := B) M).toLinearEquiv.annihilator_eq]
    exact annihilator_map_le_baseChange
  ext b
  have hb : b - algebraMap S B (χ b) ∈ RingHom.ker χ.toRingHom :=
    RingHom.mem_ker.mpr (by simp)
  have ht : ψ (b - algebraMap S B (χ b)) = 0 := he hb
  rw [map_sub, ψ.commutes, sub_eq_zero] at ht
  exact ht

include hpo in
/-- The annihilator ideal of a line representation extends under arbitrary
base change. No reducedness or flatness is required. -/
theorem annihilator_extendScalars_of_invertible (M : ModuleCat.{u} A)
    (h : Module.Invertible R ((F).obj M)) :
    Module.annihilator B ((Q).obj M) =
      (Module.annihilator A M).map (algebraMap A B) := by
  rw [← ker_lineCharacter S _ (invertible_restrictScalars_extendScalars R A S B M h),
    lineCharacter_extendScalars R A S B M h, ker_baseChangeCharacter, ker_lineCharacter]

local notation "Pairs" => Discrete (A →ₐ[R] R) ×
  Core (ObjectProperty.FullSubcategory (invertibleModules R))
local notation "Pairs'" => Discrete (B →ₐ[S] S) ×
  Core (ObjectProperty.FullSubcategory (invertibleModules S))

/-- Base change of the parameter groupoid of a character and an invertible module. -/
def linePairBaseChange : Pairs ⥤ Pairs' :=
  (Discrete.functor fun χ : A →ₐ[R] R ↦ Discrete.mk (baseChangeCharacter S B χ)).prod
    (InvertibleModules.extendScalars (algebraMap R S)).core

@[simp] theorem linePairBaseChange_obj_fst (p : Pairs) :
    ((linePairBaseChange R A S B).obj p).1 = Discrete.mk (baseChangeCharacter S B p.1.as) := by
  rfl

@[simp] theorem linePairBaseChange_obj_snd (p : Pairs) :
    ((linePairBaseChange R A S B).obj p).2 =
      (InvertibleModules.extendScalars (algebraMap R S)).core.obj p.2 := by rfl

@[simp] theorem linePairBaseChange_map_snd {p q : Pairs} (a : p ⟶ q) :
    ((linePairBaseChange R A S B).map a).2 =
      eqToHom (linePairBaseChange_obj_snd R A S B p) ≫
        (InvertibleModules.extendScalars (algebraMap R S)).core.map a.2 ≫
          eqToHom (linePairBaseChange_obj_snd R A S B q).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

open scoped ChangeOfRings TensorProduct

/-- Extending an action through a character amounts to extending the
underlying module and restricting along the extended character. This holds
for arbitrary modules, including those that are not invertible. -/
def restrictCharacterExtendIso (χ : A →ₐ[R] R) :
    restrictScalars.{u} (χ : A →+* R) ⋙ Q ≅
      P ⋙ restrictScalars (baseChangeCharacter S B χ : B →+* S) := by
  let : Algebra A R := χ.toRingHom.toAlgebra
  let : Algebra B S := (baseChangeCharacter S B χ).toRingHom.toAlgebra
  let : Algebra A S := ((algebraMap R S).comp χ.toRingHom).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun a ↦
    (baseChangeCharacter_algebraMap R A S B χ a).symm
  have : Algebra.IsPushout A R B S :=
    CommRingCat.isPushout_iff_isPushout.mp (isPushout_baseChangeCharacter χ)
  exact restrictExtendPushoutIso A R B S

@[simp]
lemma restrictCharacterExtendIso_hom_app_tmul (χ : A →ₐ[R] R) (M : ModuleCat.{u} R)
    (b : B) (m : M) :
    (show (Q).obj ((restrictScalars (χ : A →+* R)).obj M) ⟶
      (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M) from
      (restrictCharacterExtendIso R A S B χ).hom.app M)
      (b ⊗ₜ[A, algebraMap A B] (show (restrictScalars (χ : A →+* R)).obj M from m)) =
      (show (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M)
        from baseChangeCharacter S B χ b ⊗ₜ[R, algebraMap R S] m) := by
  let : Algebra A R := χ.toRingHom.toAlgebra
  let : Algebra B S := (baseChangeCharacter S B χ).toRingHom.toAlgebra
  let : Algebra A S := ((algebraMap R S).comp χ.toRingHom).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun a ↦
    (baseChangeCharacter_algebraMap R A S B χ a).symm
  have : Algebra.IsPushout A R B S :=
    CommRingCat.isPushout_iff_isPushout.mp (isPushout_baseChangeCharacter χ)
  exact restrictExtendPushoutIso_hom_app_tmul A R B S M b m

@[simp]
lemma restrictCharacterExtendIso_inv_app_one_tmul (χ : A →ₐ[R] R) (M : ModuleCat.{u} R)
    (m : M) :
    (show (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M) ⟶
      (Q).obj ((restrictScalars (χ : A →+* R)).obj M) from
      (restrictCharacterExtendIso R A S B χ).inv.app M)
      (show (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M)
        from (1 : S) ⊗ₜ[R, algebraMap R S] m) =
      ((1 : B) ⊗ₜ[A, algebraMap A B] (show (restrictScalars (χ : A →+* R)).obj M from m)) := by
  have h := restrictCharacterExtendIso_hom_app_tmul R A S B χ M 1 m
  rw [map_one] at h
  exact (congrArg ((restrictCharacterExtendIso R A S B χ).inv.app M) h.symm).trans
    (((restrictCharacterExtendIso R A S B χ).app M).hom_inv_id_apply _)

/-- The parameterized representation functor commutes with base change,
naturally in the pair of character and line. -/
def lineRepresentationBaseChangeIso :
    lineRepresentation R A ⋙ (Q).core ≅ linePairBaseChange R A S B ⋙ lineRepresentation S B := by
  refine eqToIso (congrArg (fun G ↦ G ⋙ (Q).core) (lineRepresentation_def R A)) ≪≫
    ?_ ≪≫ eqToIso (congrArg (fun G ↦ linePairBaseChange R A S B ⋙ G)
      (lineRepresentation_def S B).symm)
  refine NatIso.ofComponents (fun p ↦ Core.isoMk
    ((restrictCharacterExtendIso R A S B p.1.as).app p.2.of.obj)) ?_
  · rintro ⟨⟨χ⟩, L⟩ ⟨⟨ψ⟩, N⟩ ⟨a, b⟩
    obtain rfl : χ = ψ := Discrete.eq_of_hom a
    obtain rfl : a = 𝟙 (Discrete.mk χ) := Subsingleton.elim _ _
    simp only [linePairBaseChange, Functor.comp_map, Functor.prod_map,
      Discrete.functor_obj, Functor.uncurry_discrete_map]
    apply Core.hom_ext
    exact (restrictCharacterExtendIso R A S B χ).hom.naturality b.iso.hom.hom

/-- The parameter functor is the product of pullback of characters with
scalar extension on the groupoid of lines. -/
theorem linePairBaseChange_def :
    linePairBaseChange R A S B =
      (Discrete.functor fun χ : A →ₐ[R] R ↦ Discrete.mk (baseChangeCharacter S B χ)).prod
        (InvertibleModules.extendScalars (algebraMap R S)).core := by rfl

@[simp] theorem linePairBaseChange_map_fst {p q : Pairs} (a : p ⟶ q) :
    ((linePairBaseChange R A S B).map a).1 =
      Discrete.eqToHom (by simp [Discrete.eq_of_hom a.1]) :=
  Subsingleton.elim _ _

/-- The module of the extended pair is the extended line with the pulled back action. -/
theorem lineRepresentation_obj_baseChange_of (p : Pairs) :
    ((lineRepresentation S B).obj ((linePairBaseChange R A S B).obj p)).of =
      (restrictScalars (baseChangeCharacter S B p.1.as).toRingHom).obj ((P).obj p.2.of.obj) := by
  rw [lineRepresentation_obj_of, linePairBaseChange_obj_fst, linePairBaseChange_obj_snd]
  rfl

@[simp] theorem lineRepresentationBaseChangeIso_hom_app_iso (p : Pairs) :
    ((lineRepresentationBaseChangeIso R A S B).hom.app p).iso =
      eqToIso (congrArg (Q).obj (lineRepresentation_obj_of R A p)) ≪≫
        (restrictCharacterExtendIso R A S B p.1.as).app p.2.of.obj ≪≫
          (eqToIso (lineRepresentation_obj_baseChange_of R A S B p)).symm := by
  apply Iso.ext
  simp [lineRepresentationBaseChangeIso, Core.eqToHom_iso,
    NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  rfl

@[simp] theorem lineRepresentationBaseChangeIso_inv_app_iso (p : Pairs) :
    ((lineRepresentationBaseChangeIso R A S B).inv.app p).iso =
      eqToIso (lineRepresentation_obj_baseChange_of R A S B p) ≪≫
        ((restrictCharacterExtendIso R A S B p.1.as).app p.2.of.obj).symm ≪≫
          (eqToIso (congrArg (Q).obj (lineRepresentation_obj_of R A p))).symm := by
  apply Iso.ext
  simp [lineRepresentationBaseChangeIso, Core.eqToHom_iso,
    NatTrans.comp_app, eqToIso.hom, eqToIso.inv, eqToHom_app]
  rfl

end ModuleCat
