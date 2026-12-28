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

theorem fiberSize_pos [Finite I] (ρ : Set.range v) : 0 < fiberSize v ρ := by
  obtain ⟨i, hi⟩ := ρ.property
  have : Nonempty {i // v i = ρ.val} := ⟨⟨i, hi⟩⟩
  exact Nat.card_pos

namespace FiberOrder

variable {v}

/-- Enumerate each fibre in its given linear order. -/
def ofLinearOrder [Finite I] (l : ∀ ρ : Set.range v, LinearOrder {i // v i = ρ.val}) :
    FiberOrder v := fun ρ ↦ by
  letI := l ρ
  letI := Fintype.ofFinite {i // v i = ρ.val}
  exact (Fintype.orderIsoFinOfCardEq _ Nat.card_eq_fintype_card.symm).toEquiv

variable (s : FiberOrder v)

/-- The first label is defined on precisely the nonempty fibres. -/
def first [Finite I] (ρ : Set.range v) : {i // v i = ρ.val} :=
  s ρ ⟨0, fiberSize_pos v ρ⟩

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
