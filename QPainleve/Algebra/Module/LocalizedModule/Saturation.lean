/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import QPainleve.Algebra.Module.Submodule.Saturation

/-!
# Restricting localization to a saturated submodule

If a submodule of the target of a localization is closed under division by denominators,
its preimage localizes to it. The induced map on quotients is also a localization.
-/

public section

section CommSemiring

variable {R M W : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid W]
  [Module R M] [Module R W]

/-- Localizing the inverse image recovers a saturated submodule. -/
theorem Submodule.localized₀_comap_of_isClosed (S : Submonoid R) (p : M →ₗ[R] W)
    [IsLocalizedModule S p] (L : Submodule R W) (hL : (Submodule.saturation S).IsClosed L) :
    (L.comap p).localized₀ S p = L := by
  ext y
  rw [Submodule.mem_localized₀]
  constructor
  · rintro ⟨x, hx, s, rfl⟩
    apply Submodule.isClosed_saturation_iff.mp hL _ s.property
    exact (IsLocalizedModule.mk'_cancel' p x s).symm ▸ (show p x ∈ L from hx)
  · intro hy
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S p y
    refine ⟨x, ?_, s, rfl⟩
    rw [Submodule.mem_comap, ← IsLocalizedModule.mk'_cancel' p x s]
    exact L.smul_mem (s : R) hy

/-- A localization restricts to a localization of the preimage of a saturated submodule. -/
theorem IsLocalizedModule.submoduleComap (S : Submonoid R) (p : M →ₗ[R] W)
    [IsLocalizedModule S p] (L : Submodule R W) (hL : (Submodule.saturation S).IsClosed L) :
    IsLocalizedModule S (p.submoduleComap L) := by
  suffices ∀ (P : Submodule R M), P.localized₀ S p = L → ∀ h : P ≤ L.comap p,
      IsLocalizedModule S (p.restrict (p := P) (q := L) fun _ hx ↦ h hx) from
    this _ (L.localized₀_comap_of_isClosed S p hL) le_rfl
  intro P e h
  subst L
  exact inferInstanceAs (IsLocalizedModule S (P.toLocalized₀ S p))

end CommSemiring

open Submodule

/-- Quotienting a localization by a saturated submodule and its preimage preserves localization. -/
theorem IsLocalizedModule.mapQ_comap {R M W : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup W] [Module R M] [Module R W] (S : Submonoid R) (p : M →ₗ[R] W)
    [IsLocalizedModule S p] (L : Submodule R W) (hL : (Submodule.saturation S).IsClosed L) :
    IsLocalizedModule S ((L.comap p).mapQ L p le_rfl) := by
  let : Module (Localization S) W := IsLocalizedModule.module S p
  let : IsScalarTower R (Localization S) W := IsLocalizedModule.isScalarTower_module S p
  suffices ∀ (P : Submodule R M), P.localized₀ S p = L → ∀ h : P ≤ L.comap p,
      IsLocalizedModule S (P.mapQ L p h) from
    this _ (L.localized₀_comap_of_isClosed S p hL) le_rfl
  intro P e h
  subst L
  exact IsLocalizedModule.toLocalizedQuotient' (Localization S) S p P
