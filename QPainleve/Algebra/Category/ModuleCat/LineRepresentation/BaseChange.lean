/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.Functor
public import QPainleve.Algebra.Category.ModuleCat.Character
import TauCeti.RingTheory.Finite.FiberPoints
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
  simpa using (AlgHom.comp_eq_ofId_comp_iff_map_ker_le
    (f := AlgHom.id S B) (y := χ) (x := ψ)).mpr (by simpa using he)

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

/-- The line coordinate computes the usual scalar extension. -/
theorem linePairBaseChange_obj_snd_obj (p : Pairs) :
    ((linePairBaseChange R A S B).obj p).2.of.obj =
      (extendScalars (algebraMap R S)).obj p.2.of.obj := by
  rw [linePairBaseChange_obj_snd]
  rfl

@[simp] theorem linePairBaseChange_map_snd {p q : Pairs} (a : p ⟶ q) :
    ((linePairBaseChange R A S B).map a).2 =
      eqToHom (linePairBaseChange_obj_snd R A S B p) ≫
        (InvertibleModules.extendScalars (algebraMap R S)).core.map a.2 ≫
          eqToHom (linePairBaseChange_obj_snd R A S B q).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The parameterized representation functor commutes with base change,
naturally in the pair of character and line. -/
def lineRepresentationBaseChangeIso :
    lineRepresentation R A ⋙ (Q).core ≅ linePairBaseChange R A S B ⋙ lineRepresentation S B := by
  refine eqToIso (congrArg (fun G ↦ G ⋙ (Q).core) (lineRepresentation_def R A)) ≪≫
    ?_ ≪≫ eqToIso (congrArg (fun G ↦ linePairBaseChange R A S B ⋙ G)
      (lineRepresentation_def S B).symm)
  refine Functor.uncurryDiscreteCompIso _ _ _ fun χ ↦ ?_
  let e := Functor.isoWhiskerLeft (invertibleModules R).ι.core
    (restrictCharacterExtendIso R A S B χ).core
  refine NatIso.ofComponents (fun L ↦ e.app L) ?_
  intro L N b
  simp only [linePairBaseChange, Functor.comp_map, CategoryTheory.Prod.sectR_map,
    Functor.prod_map, Functor.uncurry_discrete_map]
  exact e.hom.naturality b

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
