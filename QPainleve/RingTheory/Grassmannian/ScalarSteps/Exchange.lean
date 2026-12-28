/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Kernel

/-! # Exchange of two adjacent scalar factors, including at a collision -/

public noncomputable section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s r : ℕ}
    {T : End R M} {a b : R}

/-- A sufficient condition for exchanging the two factors over the whole base.
The ranks r and s are those of the a and b factors respectively. The two
image conditions refer to actual subbundles, including over nonreduced rings. -/
def CanExchange (T : End R M) (a b : R) (r s : ℕ) : Prop :=
  IsUnit (a - b) ∨ (∃ P : G(s, M; R), range (T - b • 1) = P.toSubmodule) ∨
    ∃ Q : G(r, M; R), range (T - a • 1) = Q.toSubmodule

namespace CanExchange

theorem iff_isUnit_or_range :
    CanExchange T a b r s ↔ IsUnit (a - b) ∨
      (∃ P : G(s, M; R), range (T - b • 1) = P.toSubmodule) ∨
      ∃ Q : G(r, M; R), range (T - a • 1) = Q.toSubmodule := by rfl

/-- Distinct scalars with invertible difference admit exchange. -/
theorem of_isUnit (hu : IsUnit (a - b)) : CanExchange T a b r s :=
  Or.inl hu

/-- The shifted image at b is a step of quotient rank s. -/
theorem of_range_eq {P : G(s, M; R)} (hp : range (T - b • 1) = P.toSubmodule) :
    CanExchange T a b r s :=
  Or.inr (Or.inl ⟨P, hp⟩)

/-- The shifted image at a is a step of quotient rank r. -/
theorem of_range_eq_left {Q : G(r, M; R)} (hq : range (T - a • 1) = Q.toSubmodule) :
    CanExchange T a b r s :=
  Or.inr (Or.inr ⟨Q, hq⟩)

theorem symm (h : CanExchange T a b r s) : CanExchange T b a s r := by
  simpa only [CanExchange, IsUnit.sub_iff (x := b) (y := a), or_comm] using h

variable [Module.Finite R M] [Module.Projective R M]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r) (h : CanExchange T a b r s)

include hd h in
/-- On the exchange locus an input step determines a unique output step. -/
theorem existsUnique {P : G(s, M; R)} (hp : P.HasScalarSteps T a b) :
    ∃! Q : G(r, M; R), Q.HasScalarSteps T b a := by
  rcases h with hu | ⟨P', he⟩ | ⟨Q, he⟩
  · exact hp.existsUnique_of_isUnit hd hu
  · have := HasScalarSteps.eq_of_range he hp
    subst P'
    exact hp.existsUnique_of_range hd he
  · refine ⟨Q, ?_, fun _ hq ↦ (HasScalarSteps.eq_of_range he hq).symm⟩
    exact HasScalarSteps.iff_range_ker.mpr ⟨he.le, he.symm.le.trans hp.range_le_ker⟩

/-- Exchanging adjacent steps is an equivalence even when the eigenvalues
coincide, provided one shifted image is a subbundle of the indicated rank. -/
def exchange :
    {P : G(s, M; R) // P.HasScalarSteps T a b} ≃
      {Q : G(r, M; R) // Q.HasScalarSteps T b a} where
  toFun P := ⟨_, (h.existsUnique hd P.property).choose_spec.1⟩
  invFun Q := ⟨_, (h.symm.existsUnique (by simpa [add_comm] using hd) Q.property).choose_spec.1⟩
  left_inv P := Subtype.ext (by
    let Q := (h.existsUnique hd P.property).choose_spec.1
    exact ((h.symm.existsUnique (by simpa [add_comm] using hd) Q).choose_spec.2 _ P.property).symm)
  right_inv Q := Subtype.ext (by
    let P := (h.symm.existsUnique (by simpa [add_comm] using hd) Q.property).choose_spec.1
    exact ((h.existsUnique hd P).choose_spec.2 _ Q.property).symm)

@[simp] theorem exchange_symm :
    (h.exchange hd).symm = h.symm.exchange (by simpa [add_comm] using hd) := by rfl

variable (P : {P : G(s, M; R) // P.HasScalarSteps T a b})

/-- The exchanged step is characterized by the reversed incidence equations. -/
theorem exchange_eq_iff {Q : G(r, M; R)} :
    (h.exchange hd P).val = Q ↔ Q.HasScalarSteps T b a :=
  ⟨fun he ↦ he ▸ (h.exchange hd P).property, fun hq ↦
    (h.existsUnique hd P.property).unique (h.exchange hd P).property hq⟩

/-- An admissible exchange of two equal labels of equal rank fixes
the middle step. The labels can still be permuted. -/
@[simp] theorem exchange_self (h : CanExchange T a a s s)
    (hd : ∀ x, rankAtStalk (R := R) M x = s + s)
    (P : {P : G(s, M; R) // P.HasScalarSteps T a a}) :
    h.exchange hd P = P :=
  Subtype.ext ((h.exchange_eq_iff hd P).mpr P.property)

theorem exchange_eq_ker_of_range_eq (he : range (T - b • 1) = P.val.toSubmodule) :
    (h.exchange hd P).val.toSubmodule = ker (T - b • 1) := by
  have eq := HasScalarSteps.eq_of_ker (toSubmodule_ofRangeEq hd _ he).symm
    (h.exchange hd P).property
  rw [eq, toSubmodule_ofRangeEq]

theorem exchange_eq_of_range_subbundle {Q : G(r, M; R)} (he : range (T - a • 1) = Q.toSubmodule) :
    (h.exchange hd P).val = Q :=
  (HasScalarSteps.eq_of_range he (h.exchange hd P).property).symm

theorem exchange_eq_of_isUnit (hu : IsUnit (a - b)) :
    (h.exchange hd P).val.toSubmodule = ker (T - b • 1) :=
  h.exchange_eq_ker_of_range_eq hd P (P.property.range_eq_of_isUnit hu)

end CanExchange

end Module.Grassmannian
