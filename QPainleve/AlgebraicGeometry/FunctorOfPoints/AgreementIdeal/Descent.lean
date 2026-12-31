/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Flat
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import QPainleve.CategoryTheory.Functor.AgreementIdeal.Descent
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.CategoryTheory.Sites.Grothendieck

/-! # Descent of the locus of agreement along faithfully flat covers

Only separatedness for the covering topology is used. The pair of points
is already given downstairs, and need not come with equations there.
-/

public section

open CategoryTheory Opposite

universe u v

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}
    {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}
    {A B : CommAlgCat.{u} R} {x y : F.obj (op (op A))} {I : Ideal B} {f : A ⟶ B}

local notation "U" => forget₂ (CommAlgCat R) CommRingCat
local notation "G" => opOp (CommAlgCat R) ⋙ F

/-- An ideal defining agreement after a faithfully flat covering map
contracts to the agreement ideal downstairs. -/
theorem isAgreementIdeal_comap (hF : Presieve.IsSeparated J F)
    (hf : f.hom.toRingHom.FaithfullyFlat) (hc : Sieve.generate (Presieve.singleton f.op) ∈ J (op A))
    (h : (G).IsAgreementIdeal U (F.map f.op.op x) (F.map f.op.op y) I) :
    (G).IsAgreementIdeal U x y (I.comap f.hom.toRingHom) := by
  change (G).IsAgreementIdeal U ((G).map f x) ((G).map f y) I at h
  apply Functor.IsAgreementIdeal.of_map (f := f)
  · change (G).IsAgreementIdeal U _ _ ((I.comap f.hom.toRingHom).map f.hom.toRingHom)
    rwa [h.map_comap_eq hf.flat]
  · intro D g
    have sq := IsPushout.of_hasPushout f g
    refine ⟨_, _, _, sq.w, Presieve.isSeparatedFor_singleton.mp
      (Presieve.isSeparatedFor_iff_generate.mpr
      (hF _ (J.generate_singleton_mem_of_isPullback sq.op hc))), ?_⟩
    have hj : (Limits.pushout.inr f g).hom.toRingHom.FaithfullyFlat :=
      (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
        RingHom.FaithfullyFlat.isStableUnderBaseChange).of_isPushout (sq.map U).flip hf
    exact hj.injective

/-- The diagonal is closed if for every pair it is closed after some
faithfully flat cover. No global presentation of the functor is required. -/
theorem isSeparated_of_exists_isAgreementIdeal (hF : Presieve.IsSeparated J F)
    (h : ∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (op (op A))),
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        Sieve.generate (Presieve.singleton f.op) ∈ J (op A) ∧
        ∃ I, (G).IsAgreementIdeal U (F.map f.op.op x) (F.map f.op.op y) I) :
    (G).IsSeparated U := by
  refine Functor.isSeparated_iff_existsUnique_isAgreementIdeal.mpr fun A x y ↦ ?_
  obtain ⟨B, f, hf, hc, I, hi⟩ := h x y
  have hI := isAgreementIdeal_comap hF hf hc hi
  exact ⟨_, hI, fun _ hj ↦ hj.unique hI⟩

end TauCeti.FunctorOfPoints
