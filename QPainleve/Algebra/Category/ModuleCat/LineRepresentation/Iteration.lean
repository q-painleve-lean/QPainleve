/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.BaseChange

/-!
# Changing the base twice on the character and the line

The comparison on the discrete coordinate is induced by the composition
law for pullback characters. The comparison on the line is ordinary
tensor cancellation, so it remembers the full automorphism group.
-/

public noncomputable section

open CategoryTheory TauCeti Algebra.IsPushout

universe u

namespace ModuleCat

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]

local notation "Pairs" => Discrete (A →ₐ[R] R) ×
  Core (ObjectProperty.FullSubcategory (invertibleModules R))

/-- Changing the base by the identity preserves the pair of parameters. -/
def linePairBaseChangeId :
    linePairBaseChange R A R A ≅ 𝟭 _ := by
  refine eqToIso (linePairBaseChange_def R A R A) ≪≫ ?_
  let e : InvertibleModules.extendScalars (algebraMap R R) ≅
      𝟭 (invertibleModules R).FullSubcategory :=
    ((invertibleModules R).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (invertibleModules R).ι (extendScalarsId R))
  let k : (Discrete.functor fun χ : A →ₐ[R] R ↦ Discrete.mk (baseChangeCharacter R A χ)) ≅
      𝟭 _ := Discrete.natIso fun χ ↦ Discrete.eqToIso (baseChangeCharacter_self R A χ.as)
  exact NatIso.prod k e.core

/-- The line coordinate computes the usual scalar extension. -/
theorem linePairBaseChange_obj_snd_obj (p : Pairs) :
    ((linePairBaseChange R A S B).obj p).2.of.obj =
      (extendScalars (algebraMap R S)).obj p.2.of.obj := by
  rw [linePairBaseChange_obj_snd]
  rfl

@[simp] theorem linePairBaseChangeId_hom_app_snd (p : Pairs) :
    ((linePairBaseChangeId R A).hom.app p).2.iso.hom.hom =
      eqToHom (linePairBaseChange_obj_snd_obj R A R A p) ≫
        (extendScalarsId R).hom.app p.2.of.obj := by
  simp [linePairBaseChangeId, Core.eqToHom_iso, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  rfl

@[simp] theorem linePairBaseChangeId_inv_app_snd (p : Pairs) :
    ((linePairBaseChangeId R A).inv.app p).2.iso.hom.hom =
      (extendScalarsId R).inv.app p.2.of.obj ≫
        eqToHom (linePairBaseChange_obj_snd_obj R A R A p).symm := by
  simp [linePairBaseChangeId, Core.eqToHom_iso, NatTrans.comp_app, eqToIso.inv, eqToHom_app]
  rfl

variable (T C : Type u) [CommRing T] [CommRing C] [Algebra S T] [Algebra S C]
  [Algebra B C] [Algebra T C] [IsScalarTower S B C] [IsScalarTower S T C]
  [Algebra.IsPushout S B T C]

/-- Two successive changes of base act on the line by two tensor products. -/
theorem linePairBaseChangeComp_obj_snd_obj (p : Pairs) :
    ((linePairBaseChange S B T C).obj ((linePairBaseChange R A S B).obj p)).2.of.obj =
      (extendScalars (algebraMap S T)).obj
        ((extendScalars (algebraMap R S)).obj p.2.of.obj) := by
  rw [linePairBaseChange_obj_snd_obj, linePairBaseChange_obj_snd_obj]

variable [Algebra R T] [IsScalarTower R S T] [Algebra R C] [Algebra A C]
  [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]

/-- The direct change of base is naturally isomorphic to the iterated
change of base. -/
def linePairBaseChangeComp :
    letI := comp_baseChange R A S B T C
    linePairBaseChange R A T C ≅ linePairBaseChange R A S B ⋙ linePairBaseChange S B T C := by
  have := comp_baseChange R A S B T C
  refine eqToIso (linePairBaseChange_def R A T C) ≪≫ ?_ ≪≫
    eqToIso (congrArg₂ (· ⋙ ·) (linePairBaseChange_def R A S B)
      (linePairBaseChange_def S B T C)).symm
  let e : InvertibleModules.extendScalars (algebraMap R T) ≅
      InvertibleModules.extendScalars (algebraMap R S) ⋙
        InvertibleModules.extendScalars (algebraMap S T) :=
    ((invertibleModules T).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (invertibleModules R).ι
        (extendScalarsComp' _ _ _ (IsScalarTower.algebraMap_eq R S T)))
  let k : (Discrete.functor fun χ : A →ₐ[R] R ↦ Discrete.mk (baseChangeCharacter T C χ)) ≅
      (Discrete.functor fun χ : A →ₐ[R] R ↦ Discrete.mk (baseChangeCharacter S B χ)) ⋙
        (Discrete.functor fun ψ : B →ₐ[S] S ↦ Discrete.mk (baseChangeCharacter T C ψ)) :=
    Discrete.natIso fun χ ↦ Discrete.eqToIso (baseChangeCharacter_comp R A S B T C χ.as).symm
  exact NatIso.prod k e.core

@[simp] theorem linePairBaseChangeComp_hom_app_snd (p : Pairs) :
    letI := comp_baseChange R A S B T C
    ((linePairBaseChangeComp R A S B T C).hom.app p).2.iso.hom.hom =
      eqToHom (linePairBaseChange_obj_snd_obj R A T C p) ≫
        (extendScalarsComp' _ _ _ (IsScalarTower.algebraMap_eq R S T)).hom.app p.2.of.obj ≫
          eqToHom (linePairBaseChangeComp_obj_snd_obj R A S B T C p).symm := by
  have := comp_baseChange R A S B T C
  simp [linePairBaseChangeComp, Core.eqToHom_iso, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  rfl

@[simp] theorem linePairBaseChangeComp_inv_app_snd (p : Pairs) :
    letI := comp_baseChange R A S B T C
    ((linePairBaseChangeComp R A S B T C).inv.app p).2.iso.hom.hom =
      eqToHom (linePairBaseChangeComp_obj_snd_obj R A S B T C p) ≫
        (extendScalarsComp' _ _ _ (IsScalarTower.algebraMap_eq R S T)).inv.app p.2.of.obj ≫
          eqToHom (linePairBaseChange_obj_snd_obj R A T C p).symm := by
  have := comp_baseChange R A S B T C
  simp [linePairBaseChangeComp, Core.eqToHom_iso, NatTrans.comp_app, eqToIso.inv, eqToHom_app]
  rfl

end ModuleCat
