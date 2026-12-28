/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Data.Fintype.Fiber.Basic
public import Mathlib.Data.Finset.Sort

/-! # Independent orderings of the fibres of a finite map -/

public noncomputable section

namespace Function

variable {I R : Type*} (v : I → R)

/-- An enumeration of each nonempty fibre, with no order between different fibres. -/
abbrev FiberOrder :=
  ∀ ρ : Set.range v, Fin (occCount v ρ.val) ≃ {i // v i = ρ.val}

namespace FiberOrder

variable {v}

section

variable [∀ ρ : Set.range v, Finite {i // v i = ρ.val}]

/-- Enumerate each fibre in its given linear order. -/
def ofLinearOrder (l : ∀ ρ : Set.range v, LinearOrder {i // v i = ρ.val}) :
    FiberOrder v := fun ρ ↦ by
  letI := l ρ
  letI := Fintype.ofFinite {i // v i = ρ.val}
  exact (Fintype.orderIsoFinOfCardEq _
    ((occCount_def v ρ.val).trans Nat.card_eq_fintype_card).symm).toEquiv

/-- The enumeration is increasing for the specified order on each fibre. -/
theorem ofLinearOrder_strictMono (l : ∀ ρ : Set.range v, LinearOrder {i // v i = ρ.val})
    (ρ : Set.range v) :
    letI := l ρ
    StrictMono (ofLinearOrder l ρ) := by
  let := l ρ
  let := Fintype.ofFinite {i // v i = ρ.val}
  exact (Fintype.orderIsoFinOfCardEq _
    ((occCount_def v ρ.val).trans Nat.card_eq_fintype_card).symm).strictMono

end

variable (s : FiberOrder v)

include s in
/-- An enumeration witnesses finiteness of every fibre even for an infinite label set. -/
theorem finiteFiber (ρ : Set.range v) : Finite {i // v i = ρ.val} :=
  Finite.of_equiv _ (s ρ)

/-- The first label is defined on precisely the nonempty fibres. -/
def first (ρ : Set.range v) : {i // v i = ρ.val} :=
  letI := s.finiteFiber ρ
  s ρ ⟨0, (occCount_pos v ρ.val).2 ρ.property⟩

/-- The default label is the entry at position zero. -/
theorem first_def (ρ : Set.range v) :
    letI := s.finiteFiber ρ
    s.first ρ = s ρ ⟨0, (occCount_pos v ρ.val).2 ρ.property⟩ := by rfl

/-- Recover all labels without making a global ordering choice. -/
def sigmaEquiv : (Σ ρ : Set.range v, Fin (occCount v ρ.val)) ≃ I :=
  (Equiv.sigmaCongrRight s).trans
    (Equiv.sigmaSubtypeFiberEquiv v (· ∈ Set.range v) Set.mem_range_self)

@[simp] theorem sigmaEquiv_apply (ρ : Set.range v) (j : Fin (occCount v ρ.val)) :
    s.sigmaEquiv ⟨ρ, j⟩ = (s ρ j).val := by rfl

/-- A product over all labels can be evaluated in the separate fibre orders. -/
@[to_additive /-- A sum over labels can be evaluated in the separate fibre orders. -/]
theorem prod [Fintype I] [Fintype (Set.range v)] {A : Type*} [CommMonoid A] (f : I → A) :
    ∏ ρ, ∏ j, f (s ρ j).val = ∏ i, f i := by
  simpa only [Fintype.prod_sigma, sigmaEquiv_apply] using s.sigmaEquiv.prod_comp f

end FiberOrder
end Function
