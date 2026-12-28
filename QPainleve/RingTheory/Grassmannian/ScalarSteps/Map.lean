/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Exchange

/-! # Transport of adjacent scalar steps along isomorphisms -/

public noncomputable section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s r : ℕ}
    {T : End R M} {a b : R}

variable {N : Type*} [AddCommGroup N] [Module R N] {U : End R N}
    (e : M ≃ₗ[R] N) (he : Function.Semiconj e T U)

include he

/-- An intertwining isomorphism preserves the full incidence conditions. -/
theorem HasScalarSteps.congr {P : G(s, M; R)} (hp : P.HasScalarSteps T a b) :
    (e.grassmannianCongr P).HasScalarSteps U a b := by
  rw [iff_apply] at hp ⊢
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply]
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    change U (e x) = a • e x
    rw [← he x, hp.1 x hx, map_smul]
  · intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨T x - b • x, hp.2 x, by simp [he x]⟩

namespace CanExchange

private theorem range_congr (c : R) :
    range (U - c • 1) = (range (T - c • 1)).map e.toLinearMap := by
  have hc : e.toLinearMap ∘ₗ (T - c • 1) = (U - c • 1) ∘ₗ e.toLinearMap :=
    LinearMap.ext fun x ↦ by simp [he x]
  rw [← range_comp, hc, range_comp, LinearEquiv.range, Submodule.map_top]

theorem congr (h : CanExchange T a b r s) : CanExchange U a b r s := by
  rw [iff_isUnit_or_range] at h ⊢
  rcases h with hu | ⟨P, heq⟩ | ⟨Q, heq⟩
  · exact Or.inl hu
  · exact Or.inr (Or.inl ⟨e.grassmannianCongr P, by
      rw [range_congr e he, heq, LinearEquiv.toSubmodule_grassmannianCongr_apply]⟩)
  · exact Or.inr (Or.inr ⟨e.grassmannianCongr Q, by
      rw [range_congr e he, heq, LinearEquiv.toSubmodule_grassmannianCongr_apply]⟩)

variable [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r) (h : CanExchange T a b r s)

/-- Exchanging factors commutes with every isomorphism of the two-step interval. -/
theorem exchange_congr (P : {P : G(s, M; R) // P.HasScalarSteps T a b}) :
    e.grassmannianCongr (h.exchange hd P).val =
      ((h.congr e he).exchange (by rw [← rankAtStalk_eq_of_equiv e]; exact hd)
        ⟨e.grassmannianCongr P.val, P.property.congr e he⟩).val := by
  have hd' : ∀ p, rankAtStalk (R := R) N p = s + r := by
    rw [← rankAtStalk_eq_of_equiv e]
    exact hd
  exact ((h.congr e he).existsUnique hd' (P.property.congr e he)).unique
    ((h.exchange hd P).property.congr e he)
    ((h.congr e he).exchange hd' ⟨_, P.property.congr e he⟩).property

end CanExchange

end Module.Grassmannian
