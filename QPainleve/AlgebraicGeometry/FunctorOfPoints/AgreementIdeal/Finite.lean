/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Descent
import Mathlib.RingTheory.Finiteness.Descent

/-! # Finite generation of agreement ideals after descent -/

public section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory.Functor.IsAgreementIdeal

variable {R : Type u} [CommRing R] {F : CommAlgCat.{v} R ⥤ Type w}
    {A B : CommAlgCat.{v} R} {x y : F.obj A} {I : Ideal A} {K : Ideal B} {f : A ⟶ B}

local notation "U" => forget₂ (CommAlgCat R) CommRingCat

/-- Finite generation can be tested after a faithfully flat extension
using any ideal that cuts out agreement there. -/
theorem fg_iff_of_faithfullyFlat (h : F.IsAgreementIdeal U x y I)
    (hf : f.hom.toRingHom.FaithfullyFlat)
    (hk : F.IsAgreementIdeal U (F.map f x) (F.map f y) K) : I.FG ↔ K.FG := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  have : Module.FaithfullyFlat A B := hf
  have he : I.map (algebraMap A B) = K := (h.map f).unique hk
  rw [← he]
  exact ⟨fun h ↦ h.map _, Ideal.FG.of_FG_map_of_faithfullyFlat⟩

end CategoryTheory.Functor.IsAgreementIdeal

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}
    {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

local notation "U" => forget₂ (CommAlgCat R) CommRingCat
local notation "G" => opOp (CommAlgCat R) ⋙ F

/-- Local finite equations for each pair give a closed diagonal of finite
presentation. The cover and equations can both depend on the pair. -/
theorem exists_isSeparated_and_fg_agreementIdeal (hF : Presieve.IsSeparated J F)
    (h : ∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (op (op A))),
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        Sieve.generate (Presieve.singleton f.op) ∈ J (op A) ∧
        ∃ I : Ideal B, (G).IsAgreementIdeal U (F.map f.op.op x) (F.map f.op.op y) I ∧ I.FG) :
    ∃ hs : (G).IsSeparated U, ∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (op (op A))),
      (hs.agreementIdeal x y).FG := by
  have hs : (G).IsSeparated U := by
    refine isSeparated_of_exists_isAgreementIdeal hF fun A x y ↦ ?_
    obtain ⟨B, f, hf, hc, I, hi, -⟩ := h x y
    exact ⟨B, f, hf, hc, I, hi⟩
  refine ⟨hs, fun A x y ↦ ?_⟩
  obtain ⟨B, f, hf, -, I, hi, hg⟩ := h x y
  exact ((hs.isAgreementIdeal x y).fg_iff_of_faithfullyFlat hf hi).mpr hg

end TauCeti.FunctorOfPoints
