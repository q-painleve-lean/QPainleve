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

local notation "J" => fppfTopologyAlgebraic R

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

variable {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type w} (p : T.op ⋙ F.moduliFunctor ⟶ G)

local notation "U" => forget₂ (CommAlgCat R) CommRingCat
local notation "H" => opOp (CommAlgCat R) ⋙ G

/-- For a local presentation by isomorphism classes, the ideal of a pair
of sections cuts out equality precisely when it cuts out local isomorphism
of their representatives on all test algebras. -/
theorem isAgreementIdeal_moduliClass_iff_cutsOutOn [Presheaf.IsLocallyInjective J p]
    (hG : Presieve.IsSeparated J G) (x y : F.obj (.mk (op (T.obj (op A))))) (I : Ideal A) :
    (H).IsAgreementIdeal U (p.app (op (op A)) (F.moduliClass x))
      (p.app _ (F.moduliClass y)) I ↔ I.CutsOutOn (FppfLocally (F.IsomorphicOver T x y)) := by
  exact (isAgreementIdeal_app_iff p hG (A := A) (F.moduliClass x) (F.moduliClass y) I).trans
    (close_eq_vanishingSieve_iff_cutsOutOn (Q := F.IsomorphicOver T x y)
      (fun _ f ↦ F.equalizerSieve_moduliClass_iff_isomorphicOver T x y f) I)

/-- The diagonal of the sheaf of classes is closed of finite presentation
exactly when fppf local isomorphism of each pair of objects over an affine
test object is defined by finitely many equations. No stack hypothesis on
the presentation is required. -/
theorem exists_isSeparated_and_fg_agreementIdeal_iff_isomorphicOver
    [Presheaf.IsLocallyInjective J p] [Presheaf.IsLocallySurjective J p]
    (hG : Presieve.IsSeparated J G) :
    (∃ hs : (H).IsSeparated U, ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : G.obj (op (op B))),
      (hs.agreementIdeal x y).FG) ↔
    ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : F.obj (.mk (op (T.obj (op B))))),
      ∃ I : Ideal B, I.FG ∧ I.CutsOutOn (FppfLocally (F.IsomorphicOver T x y)) := by
  rw [exists_isSeparated_and_fg_agreementIdeal_iff_close_equalizerSieve p
    (fppfTopologyAlgebraic_le_fpqcTopology R) hG]
  apply forall_congr'
  intro B
  erw [(F.moduliClass_surjective (op (T.obj (op B)))).forall₂]
  simp only [← isAgreementIdeal_app_iff p hG]
  exact forall_congr' fun x ↦ forall_congr' fun y ↦ exists_congr fun I ↦
    and_congr_right' (F.isAgreementIdeal_moduliClass_iff_cutsOutOn T p hG x y I)

end CategoryTheory.Pseudofunctor
