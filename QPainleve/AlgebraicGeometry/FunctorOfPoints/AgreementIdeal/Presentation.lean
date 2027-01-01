/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Equalizer
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Finite

/-! # Closed diagonal from a local presentation -/

public section

open CategoryTheory Opposite

universe u v

namespace TauCeti.FunctorOfPoints

open CategoryTheory.Presheaf TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}
    {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ} {A : CommAlgCat.{u} R}

local notation "U" => forget₂ (CommAlgCat R) CommRingCat
local notation "H" => opOp (CommAlgCat R) ⋙ G

variable (p : F ⟶ G)

/-- Agreement of the images is cut out by the closure of equality of
representatives. This direction only needs local injectivity. -/
theorem isAgreementIdeal_app_iff [IsLocallyInjective J p]
    (hG : Presieve.IsSeparated J G) (x y : F.obj (op (op A))) (I : Ideal A) :
    (H).IsAgreementIdeal U (p.app _ x) (p.app _ y) I ↔
      J.close (equalizerSieve (F := F) x y) = vanishingSieve A I := by
  rw [isAgreementIdeal_iff_equalizerSieve_eq, close_equalizerSieve p (by exact hG)]

/-- Given local representatives, it suffices to find agreement ideals on
pairs of representatives. Their common lifting sieve can depend on the pair. -/
theorem isSeparated_of_exists_isAgreementIdeal_app
    [IsLocallySurjective J p] [IsLocallySurjective (fpqcTopology R) p]
    (hG : Presieve.IsSeparated J G)
    (h : ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : F.obj (op (op B))),
      ∃ I, (H).IsAgreementIdeal U (p.app _ x) (p.app _ y) I) :
    (H).IsSeparated U := by
  refine Functor.isSeparated_iff_existsUnique_isAgreementIdeal.mpr fun B x y ↦ ?_
  have hT := J.intersection_covering (imageSieve_mem J p x) (imageSieve_mem J p y)
  have hTfpqc := (fpqcTopology R).intersection_covering
    (imageSieve_mem (fpqcTopology R) p x) (imageSieve_mem (fpqcTopology R) p y)
  refine existsUnique_isAgreementIdeal_of_cover hTfpqc hG hT ?_
  rintro C f ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [← ha, ← hb]
  exact h a b

/-- Finite generation of the diagonal ideals is detected on any locally
surjective presentation of a separated functor. -/
theorem fg_agreementIdeal_iff_forall_app [IsLocallySurjective (fpqcTopology R) p]
    (hs : (H).IsSeparated U) :
    (∀ ⦃B : CommAlgCat.{u} R⦄ (x y : G.obj (op (op B))), (hs.agreementIdeal x y).FG) ↔
      ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : F.obj (op (op B))),
        (hs.agreementIdeal (p.app _ x) (p.app _ y)).FG := by
  refine ⟨fun h _ _ _ ↦ h _ _, fun h B x y ↦ ?_⟩
  refine ((hs.isAgreementIdeal x y).fg_iff_of_cover
    ((fpqcTopology R).intersection_covering (imageSieve_mem _ p x) (imageSieve_mem _ p y))).mpr ?_
  rintro C f ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  erw [← ha, ← hb]
  exact ⟨_, h a b, hs.isAgreementIdeal _ _⟩

/-- The diagonal is closed exactly when local equality on each pair of
representatives is defined by an ideal, without a finiteness condition. -/
theorem isSeparated_iff_close_equalizerSieve
    [IsLocallyInjective J p] [IsLocallySurjective J p]
    [IsLocallySurjective (fpqcTopology R) p] (hG : Presieve.IsSeparated J G) :
    (H).IsSeparated U ↔ ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : F.obj (op (op B))),
      ∃ I : Ideal B, J.close (equalizerSieve (F := F) x y) = vanishingSieve B I := by
  simp only [← isAgreementIdeal_app_iff p hG]
  exact ⟨fun hs _ _ _ ↦ ⟨_, hs.isAgreementIdeal _ _⟩,
    isSeparated_of_exists_isAgreementIdeal_app p hG⟩

/-- A locally bijective presentation detects a closed diagonal of finite
presentation by the local equalities of its sections. The source need not
be a sheaf or preserve finite products. -/
theorem exists_isSeparated_and_fg_agreementIdeal_iff_close_equalizerSieve
    [IsLocallyInjective J p] [IsLocallySurjective J p]
    [IsLocallySurjective (fpqcTopology R) p] (hG : Presieve.IsSeparated J G) :
    (∃ hs : (H).IsSeparated U, ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : G.obj (op (op B))),
      (hs.agreementIdeal x y).FG) ↔
    ∀ ⦃B : CommAlgCat.{u} R⦄ (x y : F.obj (op (op B))),
      ∃ I : Ideal B, I.FG ∧ J.close (equalizerSieve (F := F) x y) = vanishingSieve B I := by
  constructor
  · rintro ⟨hs, hf⟩ B x y
    exact ⟨_, hf _ _, (isAgreementIdeal_app_iff p hG x y _).mp (hs.isAgreementIdeal _ _)⟩
  · intro h
    have hs := (isSeparated_iff_close_equalizerSieve p hG).mpr fun B x y ↦
      (h x y).imp fun _ hI ↦ hI.2
    refine ⟨hs, (fg_agreementIdeal_iff_forall_app p hs).mpr fun B x y ↦ ?_⟩
    obtain ⟨I, hi, hI⟩ := h x y
    rwa [(hs.isAgreementIdeal _ _).unique ((isAgreementIdeal_app_iff p hG x y I).mpr hI)]

end TauCeti.FunctorOfPoints
