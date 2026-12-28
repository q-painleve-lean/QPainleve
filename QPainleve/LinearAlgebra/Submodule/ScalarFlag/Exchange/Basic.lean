/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Interval.Lift
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Interval.Exchange
import QPainleve.LinearAlgebra.Exact.Rank

/-! # The unique middle submodule after an admissible exchange -/

public noncomputable section

open Module Grassmannian Submodule.Subquotient
open scoped Module.Grassmannian

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {a b : R} {r s : ℕ} {U L V : Submodule R M}

/-- Candidate for the new intermediate stage in the original module.
Here `r` is the old lower rank, and `s` is the old upper rank. -/
def exchangeStep (T : End R M) (a b : R) (r s : ℕ) (U V : Submodule R M) : Submodule R M :=
  if r ≤ s then V ⊓ U.comap (T - b • 1) else V.map (T - a • 1) ⊔ U

/-- For a larger new first factor the formula uses the kernel. -/
theorem exchangeStep_of_le (h : r ≤ s) :
    exchangeStep T a b r s U V = V ⊓ U.comap (T - b • 1) := by
  rw [exchangeStep, ite_eq_left h]

/-- For a strictly smaller new first factor the formula uses the image. -/
theorem exchangeStep_of_lt (h : s < r) :
    exchangeStep T a b r s U V = V.map (T - a • 1) ⊔ U := by
  rw [exchangeStep, ite_eq_right h.not_ge]

namespace IsScalarStep

variable (f : IsScalarStep T a r U L) (g : IsScalarStep T b s L V)
    (hv : V ≤ V.comap T) (hu : U ≤ U.comap T)
    (h : CanExchange (Subquotient.map T hv hu) a b r s)

include f g h

/-- On the exchange locus the ambient formula produces the unique
middle submodule with the two sets of scalar and rank data reversed. -/
theorem exchange_iff (Z : Submodule R M) :
    IsScalarStep T b s U Z ∧ IsScalarStep T a r Z V ↔ Z = exchangeStep T a b r s U V := by
  have := f.finite
  have := f.projective
  have := g.finite
  have := g.projective
  have := finite_subquotient_trans (R := R) g.le f.le
  have := projective_subquotient_trans (R := R) g.le f.le
  have hd (x) : rankAtStalk (R := R) (V.Subquotient U) x = s + r := by
    obtain ⟨he, hi, hs⟩ := shortExact_restrictScalars R g.le f.le
    rw [he.rankAtStalk_eq_add_of_flat hi hs, f.rank, g.rank, add_comm]
  let P := middle f.le g.rank
  have hp : P.HasScalarSteps (Subquotient.map T hv hu) a b :=
    (middle_hasScalarSteps_iff g.le f.le hv hu g.rank a b).mpr ⟨f.scalar, g.scalar⟩
  let Q := h.exchange hd ⟨P, hp⟩
  have he : intermediate V U Q.val.toSubmodule = exchangeStep T a b r s U V := by
    rcases le_or_gt r s with hrs | hrs
    · rw [exchangeStep_of_le hrs]
      exact intermediate_exchange_eq_inf hv hu hd h _ hrs
    · rw [exchangeStep_of_lt hrs]
      exact intermediate_exchange_eq_sup hv hu hd h _ (f.le.trans g.le) hrs.le
  rw [← he]
  constructor
  · rintro ⟨z, w⟩
    have := w.finite
    have := w.projective
    have hw := (middle_hasScalarSteps_iff w.le z.le hv hu w.rank b a).mpr ⟨z.scalar, w.scalar⟩
    have eq : Q.val = middle z.le w.rank := (h.exchange_eq_iff hd _).mpr hw
    rw [eq, intermediate_middle w.le z.le]
  · rintro rfl
    exact isScalarStep_intermediate (f.le.trans g.le) hv hu
      (by rw [add_comm]; exact hd) Q.property

/-- Exchanging back gives the original intermediate submodule. -/
theorem exchangeStep_reverse : exchangeStep T b a s r U V = L := by
  obtain ⟨hl, hr⟩ := (f.exchange_iff g hv hu h _).mpr rfl
  exact ((hl.exchange_iff hr hv hu h.symm _).mp ⟨f, g⟩).symm

end IsScalarStep

/-- At a repeated scalar and rank every admissible exchange fixes the middle stage. -/
theorem IsScalarStep.exchangeStep_eq (f : IsScalarStep T a r U L) (g : IsScalarStep T a r L V)
    (hv : V ≤ V.comap T) (hu : U ≤ U.comap T)
    (h : CanExchange (Subquotient.map T hv hu) a a r r) :
    exchangeStep T a a r r U V = L :=
  f.exchangeStep_reverse g hv hu h

end Submodule
