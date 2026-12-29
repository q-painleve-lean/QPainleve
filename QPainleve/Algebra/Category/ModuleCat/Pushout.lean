/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.Character
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp

/-!
# Scalar restriction and extension in a pushout square

For a pushout `B = S ⊗[R] A`, the underlying `S`-module of `B ⊗[A] M`
is canonically `S ⊗[R] M`. We assemble the tensor cancellation equivalence
into a natural isomorphism and compare it with iterated scalar extension.
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace ModuleCat

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]

local notation "F" => restrictScalars (algebraMap R A)
local notation "F'" => restrictScalars (algebraMap S B)
local notation "P" => extendScalars (algebraMap R S)
local notation "Q" => extendScalars (algebraMap A B)

private def pushoutComponent (M : ModuleCat.{u} A) :
    (P).obj ((F).obj M) ≅ (F').obj ((Q).obj M) := by
  let _ : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := isScalarTower_restrictScalars_algebraMap M
  have : Algebra.IsPushout R S A B := Algebra.IsPushout.symm inferInstance
  exact extendScalarsAlgebraMapIso ((F).obj M) ≪≫
    (Algebra.IsPushout.cancelBaseChange R S A B M).symm.toModuleIso ≪≫
    (restrictScalarsAlgebraMapIso (R := S) (S := B) (B ⊗[A] M)).symm ≪≫
    (F').mapIso (extendScalarsAlgebraMapIso M).symm

private lemma pushoutComponent_tmul (M : ModuleCat.{u} A) (s : S) (m : M) :
    (pushoutComponent R A S B M).hom
        (s ⊗ₜ[R, algebraMap R S] (show (F).obj M from m)) =
      (show (F').obj ((Q).obj M) from algebraMap S B s ⊗ₜ[A, algebraMap A B] m) := by
  let _ : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := isScalarTower_restrictScalars_algebraMap M
  have : Algebra.IsPushout R S A B := Algebra.IsPushout.symm inferInstance
  dsimp only [pushoutComponent, Iso.trans_hom, ConcreteCategory.comp_apply]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    extendScalarsAlgebraMapIso_hom_tmul, restrictScalars.map_apply,
    restrictScalarsAlgebraMapIso_inv_apply]
  exact (congrArg (extendScalarsAlgebraMapIso (S := B) M).inv
    (Algebra.IsPushout.cancelBaseChange_symm_tmul R S A B M s m)).trans
      (extendScalarsAlgebraMapIso_inv_tmul M (algebraMap S B s) m)

/-- Scalar extension commutes with restriction across a pushout square. -/
def restrictExtendPushoutIso :
    F ⋙ P ≅ Q ⋙ F' :=
  NatIso.ofComponents (pushoutComponent R A S B) fun {M N} g ↦ by
    apply ExtendScalars.hom_ext
    intro m
    have he := ExtendScalars.map_tmul (algebraMap R S) ((F).map g) 1 m
    exact (congrArg (pushoutComponent R A S B N).hom he).trans
      ((pushoutComponent_tmul R A S B N 1 (g m)).trans
        ((ExtendScalars.map_tmul (algebraMap A B) g (algebraMap S B 1) m).symm.trans
          (congrArg ((F').map ((Q).map g)) (pushoutComponent_tmul R A S B M 1 m).symm)))

@[simp]
lemma restrictExtendPushoutIso_hom_app_tmul (M : ModuleCat.{u} A) (s : S) (m : M) :
    (show (P).obj ((F).obj M) ⟶
      (F').obj ((Q).obj M) from
      (restrictExtendPushoutIso R A S B).hom.app M)
        (s ⊗ₜ[R, algebraMap R S] (show (F).obj M from m)) =
      (show (F').obj ((Q).obj M) from algebraMap S B s ⊗ₜ[A, algebraMap A B] m) :=
  pushoutComponent_tmul _ _ _ _ _ _ _

@[simp]
lemma restrictExtendPushoutIso_inv_app_tmul (M : ModuleCat.{u} A) (s : S) (m : M) :
    (show (F').obj ((Q).obj M) ⟶
      (P).obj ((F).obj M) from
      (restrictExtendPushoutIso R A S B).inv.app M)
        (show (F').obj ((Q).obj M) from algebraMap S B s ⊗ₜ[A, algebraMap A B] m) =
      (s ⊗ₜ[R, algebraMap R S] (show (F).obj M from m)) := by
  rw [← restrictExtendPushoutIso_hom_app_tmul R A S B]
  exact ((restrictExtendPushoutIso R A S B).app M).hom_inv_id_apply _

private lemma restrictExtendPushoutIso_hom_app_one_tmul (M : ModuleCat.{u} A) (m : M) :
    (show (P).obj ((F).obj M) ⟶
      (F').obj ((Q).obj M) from
      (restrictExtendPushoutIso R A S B).hom.app M)
        ((1 : S) ⊗ₜ[R, algebraMap R S] (show (F).obj M from m)) =
      (show (F').obj ((Q).obj M) from (1 : B) ⊗ₜ[A, algebraMap A B] m) := by
  rw [restrictExtendPushoutIso_hom_app_tmul, map_one]

@[simp]
lemma restrictExtendPushoutIso_inv_app_one_tmul (M : ModuleCat.{u} A) (m : M) :
    (show (F').obj ((Q).obj M) ⟶
      (P).obj ((F).obj M) from
      (restrictExtendPushoutIso R A S B).inv.app M)
        (show (F').obj ((Q).obj M) from (1 : B) ⊗ₜ[A, algebraMap A B] m) =
      ((1 : S) ⊗ₜ[R, algebraMap R S] (show (F).obj M from m)) := by
  rw [← restrictExtendPushoutIso_hom_app_one_tmul R A S B]
  exact ((restrictExtendPushoutIso R A S B).app M).hom_inv_id_apply _

section

open Algebra.IsPushout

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
    isPushout_baseChangeCharacter (S := S) (B := B) χ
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
    isPushout_baseChangeCharacter (S := S) (B := B) χ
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

end

variable (T C : Type u) [CommRing T] [CommRing C] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T] [Algebra R C] [Algebra S C] [Algebra A C] [Algebra B C] [Algebra T C]
  [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
  [IsScalarTower S B C] [IsScalarTower S T C] [Algebra.IsPushout S B T C]

/-- Cancelling tensor products before or after a second pushout gives
the same isomorphism under the canonical composition maps. -/
@[reassoc]
theorem restrictExtendPushoutIso_hom_app_comp (M : ModuleCat.{u} A) :
    letI := Algebra.IsPushout.comp_baseChange R A S B T C
    (restrictExtendPushoutIso R A T C).hom.app M ≫
      (restrictScalars (algebraMap T C)).map
        ((extendScalarsComp' _ _ _ (IsScalarTower.algebraMap_eq A B C)).hom.app M) =
    (extendScalarsComp' _ _ _ (IsScalarTower.algebraMap_eq R S T)).hom.app ((F).obj M) ≫
      (extendScalars (algebraMap S T)).map ((restrictExtendPushoutIso R A S B).hom.app M) ≫
        (restrictExtendPushoutIso S B T C).hom.app ((Q).obj M) := by
  have := Algebra.IsPushout.comp_baseChange R A S B T C
  apply ExtendScalars.hom_ext
  intro m
  have he := extendScalarsComp'_hom_app_one_tmul _ _ _ (IsScalarTower.algebraMap_eq R S T)
    ((F).obj M) m
  have ha := extendScalarsComp'_hom_app_one_tmul _ _ _ (IsScalarTower.algebraMap_eq A B C)
    M m
  let k := (extendScalars (algebraMap S T)).map ((restrictExtendPushoutIso R A S B).hom.app M)
  let t := (restrictExtendPushoutIso S B T C).hom.app ((Q).obj M)
  have hk := ExtendScalars.map_tmul (algebraMap S T) ((restrictExtendPushoutIso R A S B).hom.app M)
    1 ((1 : S) ⊗ₜ[R, algebraMap R S] m)
  have hx := congrArg (fun z : (F').obj ((Q).obj M) ↦ (1 : T) ⊗ₜ[S, algebraMap S T] z)
    (restrictExtendPushoutIso_hom_app_one_tmul R A S B M m)
  exact (congrArg ((restrictScalars (algebraMap T C)).map
      ((extendScalarsComp' _ _ _ (IsScalarTower.algebraMap_eq A B C)).hom.app M))
      (restrictExtendPushoutIso_hom_app_one_tmul R A T C M m)).trans
    (ha.trans ((congrArg t ((congrArg k he).trans (hk.trans hx))).trans
      (restrictExtendPushoutIso_hom_app_one_tmul S B T C _ _)).symm)

end ModuleCat
