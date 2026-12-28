/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Primary.Consecutive

/-! # Kernel and image tests for the map between consecutive primary grades -/

public section

namespace Submodule

open Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {μ : R} {Q P : Submodule R M}

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

namespace IsScalarFlag

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F)

include H

variable {i j : Fin n} (hi : c i = μ) (hj : c j = μ) (hlt : i < j)
    (hu : ∀ k, i < k → k < j → IsUnit (c k - μ))

include hi hj hlt hu

/-- Injectivity requires every primary vector whose image falls below
the earlier occurrence to lie at the intervening stage. -/
theorem primaryLink_injective_iff :
    Function.Injective (H.primaryLink hi hj hlt hu) ↔
      (F j.succ ⊓ E) ⊓ (F i.castSucc).comap D ≤ F i.succ := by
  rw [primaryLink_eq, Subquotient.map_injective_iff]
  constructor
  · intro h x hx
    have he := H.primary_le_comap hj hx.1
    have hy := h (show x ∈ (F j.succ ⊓ E) ⊓ (F i.castSucc ⊓ E).comap D from
      ⟨hx.1, hx.2, he.2⟩)
    rw [H.primary_gap hlt hu] at hy
    exact hy.1
  · intro h x hx
    rw [H.primary_gap hlt hu]
    exact ⟨h ⟨hx.1, hx.2.1⟩, hx.1.2⟩

/-- Surjectivity can be tested modulo the entire lower step in the
original flag, without choosing representatives in a complement. -/
theorem primaryLink_surjective_iff :
    Function.Surjective (H.primaryLink hi hj hlt hu) ↔
      F i.succ ⊓ E ≤ (F j.succ ⊓ E).map D ⊔ F i.castSucc := by
  rw [primaryLink_eq, Subquotient.map_surjective_iff]
  refine ⟨fun h ↦ h.trans (sup_le_sup le_rfl inf_le_left), fun h x hx ↦ ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, z, hz, he⟩ := mem_sup.mp (h hx)
  have hy' : (D) y ∈ E := (H.primary_le_comap hj hy).2
  exact mem_sup.mpr ⟨_, mem_map_of_mem hy, z, ⟨hz, by
    rw [← he] at hx
    exact ((E).add_mem_iff_right hy').mp hx.2⟩, he⟩

/-- A flag-preserving intertwiner gives a commuting square on the
two primary grades, without a choice of splitting of the flag. -/
theorem primaryLink_naturality {N : Type*} [AddCommGroup N] [Module R N]
    {U : Module.End R N} {A B : Submodule R N} {G : Fin (n + 1) → Submodule R N}
    {d' : Fin n → ℕ} (H' : IsScalarFlag U c d' A B G) (f : M →ₗ[R] N)
    (hf : U.comp f = f.comp T) (h : ∀ k, F k ≤ (G k).comap f) :
    let h' : ∀ k, F k ⊓ E ≤ (G k ⊓ U.maxGenEigenspace μ).comap f :=
      fun k _ hx ↦ ⟨h k hx.1, mapsTo_genEigenspace_of_comp f hf μ ⊤ hx.2⟩
    (H'.primaryLink hi hj hlt hu).comp (Subquotient.map f (h' j.succ) (h' j.castSucc)) =
      (Subquotient.map f (h' i.succ) (h' i.castSucc)).comp (H.primaryLink hi hj hlt hu) := by
  intro h'
  rw [primaryLink_eq, primaryLink_eq, ← Subquotient.map_comp, ← Subquotient.map_comp]
  have he : (U - μ • (1 : Module.End R N)).comp f = f.comp (D) := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, map_sub, map_smul]
    rw [show U (f x) = f (T x) from LinearMap.congr_fun hf x]
  congr 1

end IsScalarFlag

end Submodule
