/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Basic
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Descent
public import QPainleve.CategoryTheory.Sites.EqualizerSieve
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.FiniteGeneration

/-! # Equations for equality on covering sieves -/

public section

open CategoryTheory Opposite

universe u v

namespace TauCeti.FunctorOfPoints

open CategoryTheory.Presheaf TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}
    {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ} {A : CommAlgCat.{u} R}

local notation "U" => forget₂ (CommAlgCat R) CommRingCat
local notation "H" => opOp (CommAlgCat R) ⋙ G

variable {x y : G.obj (op (op A))} {I : Ideal A} {T : Sieve (op A)}

/-- An agreement ideal represents the equalizer sieve by a closed subscheme. -/
theorem isAgreementIdeal_iff_equalizerSieve_eq :
    (H).IsAgreementIdeal U x y I ↔ equalizerSieve (F := G) x y = vanishingSieve A I := by
  constructor
  · intro h
    ext B f
    exact (h.map_eq_iff f.unop).trans (mem_vanishingSieve_iff f.unop).symm
  · intro h
    constructor
    intro B f
    change equalizerSieve (F := G) x y f.op ↔ I ≤ RingHom.ker f.hom.toRingHom
    rw [h, mem_vanishingSieve_iff]

/-- Descent of agreement ideals on a covering sieve. There need not be a
single covering algebra on which the equations are given. -/
theorem existsUnique_isAgreementIdeal_of_cover (hTfpqc : T ∈ fpqcTopology R (op A))
    (hG : Presieve.IsSeparated J G) (hT : T ∈ J (op A))
    (h : ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B), T f.op →
      ∃ I, (H).IsAgreementIdeal U (G.map f.op.op x) (G.map f.op.op y) I) :
    ∃! I, (H).IsAgreementIdeal U x y I := by
  simp only [isAgreementIdeal_iff_equalizerSieve_eq]
  refine existsUnique_vanishingSieve_of_cover hTfpqc
    (isClosed_equalizerSieve (F := G) (by exact hG) x y) hT fun B f hf ↦ ?_
  obtain ⟨I, hi⟩ := h f hf
  refine ⟨I, ?_⟩
  rw [← Quiver.Hom.unop_op f.op, pullback_equalizerSieve]
  exact isAgreementIdeal_iff_equalizerSieve_eq.mp hi

end TauCeti.FunctorOfPoints

namespace CategoryTheory.Functor.IsAgreementIdeal

open TauCeti.CommAlgCat TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {G : CommAlgCat.{u} R ⥤ Type v}
    {A : CommAlgCat.{u} R} {x y : G.obj A} {I : Ideal A} {T : Sieve (op A)}

local notation "U" => forget₂ (CommAlgCat R) CommRingCat

/-- Finite generation of an agreement ideal is local on any fpqc covering
sieve, even if the ideals are specified independently on its members. -/
theorem fg_iff_of_cover (h : G.IsAgreementIdeal U x y I) (hT : T ∈ fpqcTopology R (op A)) :
    I.FG ↔ ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B), T f.op →
      ∃ L : Ideal B, L.FG ∧ G.IsAgreementIdeal U (G.map f x) (G.map f y) L := by
  rw [fg_iff_forall_map_of_mem_fpqcTopology hT]
  refine ⟨fun hf B f ht ↦ ⟨_, hf f ht, h.map f⟩, ?_⟩
  intro hf B f ht
  obtain ⟨L, hl, hL⟩ := hf f ht
  have he : I.map f.hom.toRingHom = L := (h.map f).unique hL
  rwa [he]

end CategoryTheory.Functor.IsAgreementIdeal
