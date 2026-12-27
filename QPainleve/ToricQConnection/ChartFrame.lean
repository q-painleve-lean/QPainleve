/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Basis.ResidueExtension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The first pole bound of a toric chart

In the closed fiber choose a vector whose shift is not a scalar multiple
of it. The two prescribed lifts extend to a basis of the first window
using only elements from a given generating family.
-/

public section

open Module TensorProduct IsLocalRing Submodule

namespace QPainleve.ToricQConnection

variable {R M κ : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

local notation "k" => ResidueField R
local notation "π" => TensorProduct.mk R k M 1

/-- Extend the initial section and its translate to a basis ordered as
the chart generators followed by the translate. The chart generators
number exactly the rank jump from the initial line to the first window. -/
theorem exists_chart_frame (U : Submodule R M) [Module.Finite R U] [Module.Flat R U]
    (T : Module.End R M) (e : M) (h₀ : e ∈ U) (h₁ : T e ∈ U)
    (he : π e ≠ 0) (ht : ∀ a : k, (T.baseChange k) (π e) ≠ a • π e)
    (p : κ → U) (hp : span R (Set.range p) = ⊤) :
    ∃ (s : Set κ) (v : Unit ⊕ s → M),
      Finite s ∧ v (.inl ()) = e ∧ (∀ j : s, v (.inr j) = p j) ∧
      U = span R (Set.range (Sum.elim v (fun _ : Unit ↦ T e))) ∧
      LinearIndependent R (Sum.elim v (fun _ : Unit ↦ T e)) ∧
      Nat.card (Unit ⊕ s) + 1 = finrank R U := by
  classical
  let w : Option Unit → U := fun i ↦ i.elim ⟨T e, h₁⟩ (fun _ ↦ ⟨e, h₀⟩)
  have hw : LinearIndependent k (TensorProduct.mk R k U 1 ∘ w) := by
    apply LinearIndependent.of_comp (U.subtype.baseChange k)
    rw [linearIndependent_option, linearIndependent_unique_iff, Set.range_unique,
      mem_span_singleton]
    constructor
    · simpa [w] using he
    · rintro ⟨a, ha⟩
      apply ht a
      simpa [w] using ha.symm
  obtain ⟨s, b, hb, hp'⟩ := Basis.exists_extension_of_linearIndependent_residue w hw p hp
  let σ : Option Unit ⊕ s ≃ (Unit ⊕ s) ⊕ Unit :=
    (Equiv.sumCongr (Equiv.optionEquivSumPUnit Unit) (Equiv.refl s)).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm _ _)).trans
          (Equiv.sumAssoc _ _ _).symm))
  let c := b.reindex σ
  let v : Unit ⊕ s → M := Sum.elim (fun _ ↦ e) (fun j : s ↦ p j)
  have hc : U.subtype ∘ c = Sum.elim v (fun _ : Unit ↦ T e) := by
    funext i
    rcases i with (⟨⟩ | j) | ⟨⟩ <;> simp [c, σ, v, hb, hp', w]
  have := Module.Finite.finite_basis c
  have hs : Finite s := Finite.of_injective (fun i : s ↦ Sum.inl (Sum.inr i : Unit ⊕ s) :
    s → (Unit ⊕ s) ⊕ Unit) (Sum.inl_injective.comp Sum.inr_injective)
  refine ⟨s, v, hs, rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · rw [← hc, Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top,
      range_subtype]
  · rw [← hc]
    exact c.linearIndependent.map' _ (ker_subtype U)
  · rw [finrank_eq_nat_card_basis c, Nat.card_sum]
    simp

end QPainleve.ToricQConnection
