/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Presentation
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Vanishing
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor

/-! # The diagonal of the fppf sheaf of isomorphism classes -/

public section

open CategoryTheory Opposite

open Bicategory TauCeti.CommAlgCat TauCeti.FunctorOfPoints

universe u v w

namespace CategoryTheory.Pseudofunctor

variable {R : Type u} [CommRing R] {C : Type*} [Category* C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}) (T : (CommAlgCat.{u} R)ᵒᵖ ⥤ C)
    {A : CommAlgCat.{u} R}

local notation "Jalg" => fppfTopologyAlgebraic R

/-- Two objects over the same affine test object become isomorphic over
a specified algebra over that object. The test functor can, for example,
send an algebra to its spectrum over the ground scheme. -/
def IsomorphicOver (x y : F.obj (.mk (op (T.obj (op A)))))
    (B : Type u) [CommRing B] [Algebra A B] : Prop :=
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  let f : A ⟶ CommAlgCat.of R B := CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B)
  let r := (F.map (T.map f.op).op.toLoc).toFunctor
  Nonempty (r.obj x ≅ r.obj y)

/-- A compatible ground algebra structure can be used to evaluate the
isomorphism condition without changing the test. -/
theorem isomorphicOver_iff (x y : F.obj (.mk (op (T.obj (op A)))))
    (B : Type u) [CommRing B] [Algebra A B] [b : Algebra R B] [IsScalarTower R A B] :
    F.IsomorphicOver T x y B ↔
      let f : A ⟶ CommAlgCat.of R B := CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B)
      let r := (F.map (T.map f.op).op.toLoc).toFunctor
      Nonempty (r.obj x ≅ r.obj y) := by
  have he : b = ((algebraMap A B).comp (algebraMap R A)).toAlgebra := by
    rw [← IsScalarTower.algebraMap_eq, toAlgebra_algebraMap]
  subst b
  rfl

/-- Equality of the pulled-back classes is isomorphism over the algebra
with structure map given by the test morphism. -/
theorem equalizerSieve_moduliClass_iff_isomorphicOver
    (x y : F.obj (.mk (op (T.obj (op A))))) {B : CommAlgCat.{u} R} (f : A ⟶ B) :
    Presheaf.equalizerSieve (F := T.op ⋙ F.moduliFunctor) (X := op (op A))
      (F.moduliClass x) (F.moduliClass y) f.op ↔
      @IsomorphicOver R _ C _ F T A x y B _ f.hom.toRingHom.toAlgebra := by
  change F.moduliFunctor.map (T.map f.op).op (F.moduliClass x) =
    F.moduliFunctor.map (T.map f.op).op (F.moduliClass y) ↔ _
  rw [moduliFunctor_map_moduliClass, moduliFunctor_map_moduliClass, moduliClass_eq_iff]
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algHom f.hom
  exact (F.isomorphicOver_iff T x y B).symm

namespace IsomorphicOver

variable {F T} {x y z : F.obj (.mk (op (T.obj (op A))))}
    {B : Type u} [CommRing B] [Algebra A B]

/-- Every object is isomorphic to itself after base change. -/
@[simp] theorem refl
    (x : F.obj (.mk (op (T.obj (op A))))) (B : Type u) [CommRing B] [Algebra A B] :
    F.IsomorphicOver T x x B :=
  ⟨Iso.refl _⟩

/-- An isomorphism over the test algebra can be inverted. -/
theorem symm (h : F.IsomorphicOver T x y B) : F.IsomorphicOver T y x B := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm⟩

/-- Isomorphisms over the same test algebra compose. -/
theorem trans (h : F.IsomorphicOver T x y B) (k : F.IsomorphicOver T y z B) :
    F.IsomorphicOver T x z B := by
  obtain ⟨e⟩ := h
  obtain ⟨d⟩ := k
  exact ⟨e ≪≫ d⟩

/-- Isomorphism persists under further extension of the test algebra. -/
theorem of_isScalarTower (h : F.IsomorphicOver T x y B) (D : Type u) [CommRing D]
    [Algebra A D] [Algebra B D] [IsScalarTower A B D] : F.IsomorphicOver T x y D := by
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  let : Algebra R D := ((algebraMap B D).comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B D := .of_algebraMap_eq' rfl
  let f : A ⟶ CommAlgCat.of R B := CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B)
  let g : CommAlgCat.of R B ⟶ CommAlgCat.of R D := CommAlgCat.ofHom (IsScalarTower.toAlgHom R B D)
  have hf := F.equalizerSieve_moduliClass_iff_isomorphicOver T x y f
  change _ ↔ @IsomorphicOver R _ C _ F T A x y B _ (algebraMap A B).toAlgebra at hf
  rw [toAlgebra_algebraMap] at hf
  have hd := (F.equalizerSieve_moduliClass_iff_isomorphicOver T x y (f ≫ g)).mp
    (Sieve.downward_closed _ (hf.mpr h) g.op)
  change @IsomorphicOver R _ C _ F T A x y D _
    ((algebraMap B D).comp (algebraMap A B)).toAlgebra at hd
  rw [← IsScalarTower.algebraMap_eq, toAlgebra_algebraMap] at hd
  exact hd

open scoped StrongTrans in
/-- A strong transformation preserves isomorphism over every test algebra. -/
theorem map {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}} (η : F ⟶ G)
    (h : F.IsomorphicOver T x y B) :
    G.IsomorphicOver T ((η.app _).toFunctor.obj x) ((η.app _).toFunctor.obj y) B := by
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  let f : A ⟶ CommAlgCat.of R B := CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B)
  let g := (T.map f.op).op.toLoc
  obtain ⟨e⟩ := h
  exact ⟨(η.naturalityObjIso g x).symm ≪≫ (η.app _).toFunctor.mapIso e ≪≫
    η.naturalityObjIso g y⟩

end IsomorphicOver

/-- A map locally injective on classes preserves and reflects local
isomorphism after every extension of the test algebra. -/
theorem StrongTrans.fppfLocally_isomorphicOver_iff_of_whisker
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}} (η : F ⟶ G) (T : (CommAlgCat.{u} R)ᵒᵖ ⥤ C)
    [Presheaf.IsLocallyInjective Jalg (Functor.whiskerLeft T.op η.moduliFunctorMap)]
    {A : CommAlgCat.{u} R} (x y : F.obj (.mk (op (T.obj (op A)))))
    (B : Type u) [CommRing B] [Algebra A B] :
    FppfLocally (G.IsomorphicOver T ((η.app _).toFunctor.obj x)
      ((η.app _).toFunctor.obj y)) B ↔ FppfLocally (F.IsomorphicOver T x y) B := by
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  let q := Functor.whiskerLeft T.op η.moduliFunctorMap
  have he := Presheaf.close_equalizerSieve_app (J := fppfTopologyAlgebraic R)
    (X := op (op A)) q (F.moduliClass x) (F.moduliClass y)
  have hm (a : F.obj (.mk (op (T.obj (op A))))) :
      q.app (op (op A)) (F.moduliClass a) =
        G.moduliClass ((η.app _).toFunctor.obj a) :=
    η.moduliFunctorMap_app_moduliClass a
  erw [hm x, hm y] at he
  have hG := mem_close_ofHom_iff_fppfLocally
    (fun _ f ↦ G.equalizerSieve_moduliClass_iff_isomorphicOver T
      ((η.app _).toFunctor.obj x) ((η.app _).toFunctor.obj y) f) B
  have hF := mem_close_ofHom_iff_fppfLocally
    (fun _ f ↦ F.equalizerSieve_moduliClass_iff_isomorphicOver T x y f) B
  refine hG.symm.trans (Iff.trans ?_ hF)
  exact iff_of_eq (congrArg (fun S : Sieve (op A) ↦
    S (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B)).op) he)

variable {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type w} (p : T.op ⋙ F.moduliFunctor ⟶ G)

local notation "U" => forget₂ (CommAlgCat R) CommRingCat
local notation "H" => opOp (CommAlgCat R) ⋙ G

/-- For a local presentation by isomorphism classes, the ideal of a pair
of sections cuts out equality precisely when it cuts out local isomorphism
of their representatives on all test algebras. -/
theorem isAgreementIdeal_moduliClass_iff_cutsOutOn [Presheaf.IsLocallyInjective Jalg p]
    (hG : Presieve.IsSeparated Jalg G) (x y : F.obj (.mk (op (T.obj (op A))))) (I : Ideal A) :
    (H).IsAgreementIdeal U (p.app (op (op A)) (F.moduliClass x))
      (p.app _ (F.moduliClass y)) I ↔ I.CutsOutOn (FppfLocally (F.IsomorphicOver T x y)) := by
  exact (isAgreementIdeal_app_iff p hG (A := A) (F.moduliClass x) (F.moduliClass y) I).trans
    (close_eq_vanishingSieve_iff_cutsOutOn (Q := F.IsomorphicOver T x y)
      (fun _ f ↦ F.equalizerSieve_moduliClass_iff_isomorphicOver T x y f) I)

/-- The diagonal is closed exactly when local isomorphism of every pair
of objects is defined by equations on the test algebra. -/
theorem isSeparated_iff_isomorphicOver
    [Presheaf.IsLocallyInjective Jalg p] [Presheaf.IsLocallySurjective Jalg p]
    (hG : Presieve.IsSeparated Jalg G) :
    (H).IsSeparated U ↔
    ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : F.obj (.mk (op (T.obj (op B))))),
      ∃ I : Ideal B, I.CutsOutOn (FppfLocally (F.IsomorphicOver T x y)) := by
  have := Presheaf.isLocallySurjective_of_le (fppfTopologyAlgebraic_le_fpqcTopology R) p
    ‹Presheaf.IsLocallySurjective Jalg p›
  rw [isSeparated_iff_close_equalizerSieve p hG]
  apply forall_congr'
  intro B
  erw [(F.moduliClass_surjective (op (T.obj (op B)))).forall₂]
  simp only [← isAgreementIdeal_app_iff p hG]
  exact forall_congr' fun x ↦ forall_congr' fun y ↦ exists_congr fun I ↦
    F.isAgreementIdeal_moduliClass_iff_cutsOutOn T p hG x y I

/-- The diagonal of the sheaf of classes is closed of finite presentation
exactly when fppf local isomorphism of each pair of objects over an affine
test object is defined by finitely many equations. No stack hypothesis on
the presentation is required. -/
theorem exists_isSeparated_and_fg_agreementIdeal_iff_isomorphicOver
    [Presheaf.IsLocallyInjective Jalg p] [Presheaf.IsLocallySurjective Jalg p]
    (hG : Presieve.IsSeparated Jalg G) :
    (∃ hs : (H).IsSeparated U, ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : G.obj (op (op B))),
      (hs.agreementIdeal x y).FG) ↔
    ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : F.obj (.mk (op (T.obj (op B))))),
      ∃ I : Ideal B, I.FG ∧ I.CutsOutOn (FppfLocally (F.IsomorphicOver T x y)) := by
  have := Presheaf.isLocallySurjective_of_le (fppfTopologyAlgebraic_le_fpqcTopology R) p
    ‹Presheaf.IsLocallySurjective Jalg p›
  rw [exists_isSeparated_and_fg_agreementIdeal_iff_close_equalizerSieve p hG]
  apply forall_congr'
  intro B
  erw [(F.moduliClass_surjective (op (T.obj (op B)))).forall₂]
  simp only [← isAgreementIdeal_app_iff p hG]
  exact forall_congr' fun x ↦ forall_congr' fun y ↦ exists_congr fun I ↦
    and_congr_right' (F.isAgreementIdeal_moduliClass_iff_cutsOutOn T p hG x y I)

end CategoryTheory.Pseudofunctor
