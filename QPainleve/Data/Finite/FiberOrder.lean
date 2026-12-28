/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Sort

/-! # Independent orderings of the fibres of a finite map -/

public noncomputable section

namespace Function

variable {I R : Type*} (v : I → R)

/-- Number of labels over a point of the image. -/
abbrev fiberSize (ρ : Set.range v) := Nat.card {i // v i = ρ.val}

/-- An enumeration of each nonempty fibre, with no order between different fibres. -/
abbrev FiberOrder :=
  ∀ ρ : Set.range v, Fin (fiberSize v ρ) ≃ {i // v i = ρ.val}

theorem fiberSize_pos (ρ : Set.range v) [Finite {i // v i = ρ.val}] : 0 < fiberSize v ρ := by
  obtain ⟨i, hi⟩ := ρ.property
  have : Nonempty {i // v i = ρ.val} := ⟨⟨i, hi⟩⟩
  exact Nat.card_pos

namespace FiberOrder

variable {v}

section

variable [∀ ρ : Set.range v, Finite {i // v i = ρ.val}]

/-- Enumerate each fibre in its given linear order. -/
def ofLinearOrder (l : ∀ ρ : Set.range v, LinearOrder {i // v i = ρ.val}) :
    FiberOrder v := fun ρ ↦ by
  letI := l ρ
  letI := Fintype.ofFinite {i // v i = ρ.val}
  exact (Fintype.orderIsoFinOfCardEq _ Nat.card_eq_fintype_card.symm).toEquiv

/-- The enumeration is increasing for the specified order on each fibre. -/
theorem ofLinearOrder_strictMono (l : ∀ ρ : Set.range v, LinearOrder {i // v i = ρ.val})
    (ρ : Set.range v) :
    letI := l ρ
    StrictMono (ofLinearOrder l ρ) := by
  let := l ρ
  let := Fintype.ofFinite {i // v i = ρ.val}
  exact (Fintype.orderIsoFinOfCardEq _ Nat.card_eq_fintype_card.symm).strictMono

end

variable (s : FiberOrder v)

include s in
/-- An enumeration witnesses finiteness of every fibre even for an infinite label set. -/
theorem finiteFiber (ρ : Set.range v) : Finite {i // v i = ρ.val} :=
  Finite.of_equiv _ (s ρ)

/-- The first label is defined on precisely the nonempty fibres. -/
def first (ρ : Set.range v) : {i // v i = ρ.val} :=
  letI := s.finiteFiber ρ
  s ρ ⟨0, fiberSize_pos v ρ⟩

/-- The default label is the entry at position zero. -/
theorem first_def (ρ : Set.range v) :
    letI := s.finiteFiber ρ
    s.first ρ = s ρ ⟨0, fiberSize_pos v ρ⟩ := by rfl

/-- Recover all labels without making a global ordering choice. -/
def sigmaEquiv : (Σ ρ, Fin (fiberSize v ρ)) ≃ I :=
  (Equiv.sigmaCongrRight fun ρ ↦ (s ρ).trans
    (Equiv.subtypeEquivRight fun i ↦ (Subtype.ext_iff (a1 := Set.rangeFactorization v i)
      (a2 := ρ)).symm)).trans
      (Equiv.sigmaFiberEquiv (Set.rangeFactorization v))

@[simp] theorem sigmaEquiv_apply (ρ : Set.range v) (j : Fin (fiberSize v ρ)) :
    s.sigmaEquiv ⟨ρ, j⟩ = (s ρ j).val := by rfl

/-- A product over all labels can be evaluated in the separate fibre orders. -/
@[to_additive /-- A sum over labels can be evaluated in the separate fibre orders. -/]
theorem prod [Fintype I] [Fintype (Set.range v)] {A : Type*} [CommMonoid A] (f : I → A) :
    ∏ ρ, ∏ j, f (s ρ j).val = ∏ i, f i := by
  simpa only [Fintype.prod_sigma, sigmaEquiv_apply] using s.sigmaEquiv.prod_comp f

end FiberOrder
end Function
