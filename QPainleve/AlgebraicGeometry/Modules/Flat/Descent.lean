/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Flat.Pullback
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-! # Descent of flatness over the identity -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} (M : Y.Modules)

/-- Flatness over the local rings can be checked on any fpqc covering
family, including families whose arrows need not all be flat. -/
theorem isFlatOver_id_iff_of_mem_fpqcTopology {J : Type*} {Z : J → Scheme.{u}}
    (p : ∀ j, Z j ⟶ Y) (hp : Sieve.ofArrows Z p ∈ Scheme.fpqcTopology Y) :
    M.IsFlatOver (𝟙 Y) ↔ ∀ j, ((pullback (p j)).obj M).IsFlatOver (𝟙 (Z j)) := by
  refine ⟨fun h j ↦ h.pullback_id (p j), fun h ↦ isFlatOver_id_iff.mpr fun y ↦ ?_⟩
  obtain ⟨T, g, hg, hr, z, rfl⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_flat_mem_range_of_mem_fpqcTopology hp y
  apply (flat_stalk_pullback_iff M g z (Flat.stalkMap g z)).mp
  obtain ⟨j, a, rfl⟩ := Sieve.ofArrows.exists hr
  exact isFlatOver_id_iff.mp (IsFlatOver.of_iso ((pullbackComp a (p j)).app M)
    ((h j).pullback_id a)) z

end AlgebraicGeometry.Scheme.Modules
