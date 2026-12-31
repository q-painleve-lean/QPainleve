/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Functor.AgreementIdeal
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # The agreement ideal of two points on an affine test object

Testing equality on quotients proves uniqueness, including over nonreduced
rings. The same test computes the ideal after every base change.
-/

public noncomputable section

universe u v w

namespace CategoryTheory.Functor

variable {R : Type u} [CommRing R] {F : CommAlgCat.{v} R ⥤ Type w}
    {A B : CommAlgCat.{v} R} {x y z : F.obj A} {I J : Ideal A}

local notation "U" => forget₂ (CommAlgCat R) CommRingCat

namespace IsAgreementIdeal

/-- Agreement modulo an ideal is equivalent to containment of the
agreement ideal. -/
theorem le_iff (h : F.IsAgreementIdeal U x y I) (J : Ideal A) :
    I ≤ J ↔ F.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R J)) x =
      F.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R J)) y := by
  rw [h.map_eq_iff (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R J))]
  change I ≤ J ↔ I ≤ RingHom.ker (Ideal.Quotient.mk J)
  rw [Ideal.mk_ker]

/-- Every pair admits at most one agreement ideal. -/
theorem unique (h : F.IsAgreementIdeal U x y I) (h' : F.IsAgreementIdeal U x y J) :
    I = J :=
  le_antisymm ((h.le_iff _).mpr ((h'.le_iff _).mp le_rfl))
    ((h'.le_iff _).mpr ((h.le_iff _).mp le_rfl))

/-- The sum of the two ideals cuts out a locus of agreement of the end points. -/
theorem le_sup (h : F.IsAgreementIdeal U x z I) (h' : F.IsAgreementIdeal U x y J)
    {K : Ideal A} (h'' : F.IsAgreementIdeal U y z K) : I ≤ J ⊔ K :=
  (h.le_iff _).mpr (((h'.le_iff _).mp le_sup_left).trans ((h''.le_iff _).mp le_sup_right))

end IsAgreementIdeal

/-- A separated functor on algebras admits a unique agreement ideal for
each pair of points. -/
theorem isSeparated_iff_existsUnique_isAgreementIdeal :
    F.IsSeparated U ↔ ∀ ⦃A : CommAlgCat.{v} R⦄ (x y : F.obj A),
      ∃! I, F.IsAgreementIdeal U x y I := by
  rw [isSeparated_iff]
  constructor
  · intro h A x y
    obtain ⟨I, hi⟩ := h x y
    have hI : F.IsAgreementIdeal U x y I := ⟨fun f ↦ hi f⟩
    exact ⟨I, hI, fun _ hj ↦ hj.unique hI⟩
  · intro h A x y
    obtain ⟨I, hi, -⟩ := h x y
    exact ⟨I, fun _ f ↦ hi.map_eq_iff f⟩

namespace IsSeparated

/-- The ideal defining the inverse image of the diagonal at a pair of points. -/
def agreementIdeal (h : F.IsSeparated U) (x y : F.obj A) : Ideal A :=
  (isSeparated_iff_existsUnique_isAgreementIdeal.mp h x y).choose

/-- The canonical ideal tests equality on all algebras. -/
theorem isAgreementIdeal (h : F.IsSeparated U) (x y : F.obj A) :
    F.IsAgreementIdeal U x y (h.agreementIdeal x y) :=
  (isSeparated_iff_existsUnique_isAgreementIdeal.mp h x y).choose_spec.1

/-- The inverse image of the diagonal commutes with arbitrary algebra maps. -/
theorem map_agreementIdeal (h : F.IsSeparated U) (x y : F.obj A) (f : A ⟶ B) :
    (h.agreementIdeal x y).map f.hom.toRingHom = h.agreementIdeal (F.map f x) (F.map f y) :=
  ((h.isAgreementIdeal x y).map f).unique (h.isAgreementIdeal _ _)

@[simp] theorem agreementIdeal_eq_bot_iff (h : F.IsSeparated U) (x y : F.obj A) :
    h.agreementIdeal x y = ⊥ ↔ x = y := (h.isAgreementIdeal x y).eq_iff.symm

end IsSeparated

end CategoryTheory.Functor
