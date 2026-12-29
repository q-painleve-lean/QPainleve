/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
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

/-- A localization restricts to a localization of the preimage of a saturated submodule. -/
theorem IsLocalizedModule.submoduleComap (S : Submonoid R) (p : M →ₗ[R] W)
    [IsLocalizedModule S p] (L : Submodule R W) (hL : (Submodule.saturation S).IsClosed L) :
    IsLocalizedModule S (p.submoduleComap L) where
  map_units s := by
    refine (Module.End.isUnit_iff _).mpr ⟨fun _ _ h ↦ Subtype.ext (smul_injective p s
      (congrArg Subtype.val h)), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := ((Module.End.isUnit_iff _).mp (map_units p s)).surjective y.val
    change (s : R) • x = y.val at hx
    have h := Submodule.isClosed_saturation_iff.mp hL _ s.property x (hx.symm ▸ y.property)
    exact ⟨⟨x, h⟩, Subtype.ext hx⟩
  surj y := by
    obtain ⟨⟨x, s⟩, hx⟩ := surj S p y.val
    exact ⟨(⟨x, show p x ∈ L from hx ▸ L.smul_mem (s : R) y.property⟩, s), Subtype.ext hx⟩
  exists_of_eq {x y} h := by
    obtain ⟨s, hs⟩ := exists_of_eq (S := S) (f := p) (x₁ := x.val) (x₂ := y.val)
      (congrArg Subtype.val h)
    exact ⟨s, Subtype.ext hs⟩

end CommSemiring

open Submodule

/-- Quotienting a localization by a saturated submodule and its preimage preserves localization. -/
theorem IsLocalizedModule.mapQ_comap {R M W : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup W] [Module R M] [Module R W] (S : Submonoid R) (p : M →ₗ[R] W)
    [IsLocalizedModule S p] (L : Submodule R W) (hL : (Submodule.saturation S).IsClosed L) :
    IsLocalizedModule S ((L.comap p).mapQ L p le_rfl) where
  map_units s := by
    refine (Module.End.isUnit_iff _).mpr ⟨(isSMulRegular_quotient_iff_mem_of_smul_mem L
      (s : R)).mpr (Submodule.isClosed_saturation_iff.mp hL _ s.property), ?_⟩
    intro y
    obtain ⟨z, rfl⟩ := L.mkQ_surjective y
    obtain ⟨x, hx⟩ := ((Module.End.isUnit_iff _).mp (map_units p s)).surjective z
    exact ⟨L.mkQ x, (map_smul L.mkQ (s : R) x).symm.trans (congrArg L.mkQ hx)⟩
  surj y := by
    obtain ⟨z, rfl⟩ := L.mkQ_surjective y
    obtain ⟨⟨x, s⟩, hx⟩ := surj S p z
    exact ⟨((L.comap p).mkQ x, s), (map_smul L.mkQ (s : R) z).symm.trans (congrArg L.mkQ hx)⟩
  exists_of_eq {x y} h := by
    exact ⟨1, congrArg ((1 : R) • ·) ((mapQ_injective_iff (L.comap p) L p le_rfl).mpr le_rfl h)⟩
