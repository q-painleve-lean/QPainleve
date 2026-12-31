/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rank.Basic
public import QPainleve.RingTheory.Spectrum.Prime.Subquotient

/-! # Strictness for flags with prescribed multiplicities

An upper endpoint need only span after extension of scalars. At a lower
stage the inclusion becomes equality as soon as the target interval is
at least as long as the source interval. The test only uses the two
intervals in question, so flags with different subdivisions can be compared.
-/

public section

open Module

namespace Submodule.IsScalarFlag

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)

include H

variable {S N : Type*} [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} {T' : Module.End S N}
    {Q' P' : Submodule S N}

/-- When the upper stage spans, the inclusion at the lower stage is
strictly controlled by the two interval lengths. The result also identifies
the target interval with the scalar extension of the source interval. -/
theorem span_image_eq_and_isBaseChange_of_sum_le
    {m : ℕ} {c' : Fin m → S} {d' : Fin m → ℕ} {G : Fin (m + 1) → Submodule S N}
    (H' : IsScalarFlag T' c' d' Q' P' G)
    {j k : Fin (n + 1)} {l r : Fin (m + 1)} (hlr : G l ≤ G r)
    (hk : span S (f '' F k) = G r) (hj : span S (f '' F j) ≤ G l)
    (h : (∑ i : Fin n with j ≤ i.castSucc ∧ i.succ ≤ k, d i) ≤
      ∑ i : Fin m with l ≤ i.castSucc ∧ i.succ ≤ r, d' i) :
    span S (f '' F j) = G l ∧ IsBaseChange S (toSpanSubquotient S f (F k) (F j)) := by
  obtain ⟨hf, ht, hr⟩ := H.finite_projective_rankAtStalk_subquotient j k
  obtain ⟨-, ht', hr'⟩ := H'.finite_projective_rankAtStalk_subquotient l r
  obtain ⟨he, hb⟩ := (rankAtStalk_subquotient_le_iff_of_span_image_eq hk hj).mp
    (fun m _ ↦ by rw [hr, hr']; exact h)
  rw [inf_eq_right.mpr hlr] at he
  exact ⟨le_antisymm hj he, hb⟩

/-- For flags of the same type, spanning at the top and inclusion at
every stage give equality at every stage and base change on every interval.
The operators and the ordered scalars may be different. -/
theorem span_image_eq_and_isBaseChange
    {c' : Fin n → S} {G : Fin (n + 1) → Submodule S N}
    (H' : IsScalarFlag T' c' d Q' P' G)
    (hp : span S (f '' P) = P') (h : ∀ i, span S (f '' F i) ≤ G i) :
    (∀ i, span S (f '' F i) = G i) ∧
      ∀ i j, IsBaseChange S (toSpanSubquotient S f (F j) (F i)) := by
  rw [← H.last, ← H'.last] at hp
  have he (i) := (H.span_image_eq_and_isBaseChange_of_sum_le H' (H'.monotone (Fin.le_last i))
    hp (h i) le_rfl).1
  refine ⟨he, fun i j ↦ ?_⟩
  obtain ⟨hf, ht, hr⟩ := H.finite_projective_rankAtStalk_subquotient i j
  obtain ⟨-, ht', hr'⟩ := H'.finite_projective_rankAtStalk_subquotient i j
  exact ((rankAtStalk_subquotient_le_iff_of_span_image_eq (he j) (h i)).mp
    (fun m _ ↦ by rw [hr, hr'])).2

end Submodule.IsScalarFlag
