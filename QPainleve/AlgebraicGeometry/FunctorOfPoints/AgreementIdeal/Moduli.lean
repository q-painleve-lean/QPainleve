/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Presentation
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Isomorphism
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Vanishing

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
