/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Primary.Consecutive
import TauCeti.LinearAlgebra.End.Basic

/-! # Kernel and image tests for the map between consecutive primary grades -/

public section

namespace Submodule

open Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {μ : R}

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

variable {n : ℕ} {c : Fin n → R} {F : Fin (n + 1) → Submodule R M}
    (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)

include hm hs

variable {i j : Fin n} (hi : c i = μ) (hj : c j = μ) (hlt : i < j)
    (hu : ∀ k, i < k → k < j → IsUnit (c k - μ))

include hi hj hlt hu

/-- Injectivity requires every primary vector whose image falls below
the earlier occurrence to lie at the intervening stage. -/
theorem primaryLink_injective_iff :
    Function.Injective (primaryLink hm hs hi hj hlt hu) ↔
      (F j.succ ⊓ E) ⊓ (F i.castSucc).comap D ≤ F i.succ := by
  rw [primaryLink_eq, Subquotient.map_injective_iff]
  constructor
  · intro h x hx
    have he := primary_le_comap hs hj hx.1
    have hy := h (show x ∈ (F j.succ ⊓ E) ⊓ (F i.castSucc ⊓ E).comap D from
      ⟨hx.1, hx.2, he.2⟩)
    rw [primary_gap hm hs hlt hu] at hy
    exact hy.1
  · intro h x hx
    rw [primary_gap hm hs hlt hu]
    exact ⟨h ⟨hx.1, hx.2.1⟩, hx.1.2⟩

/-- Surjectivity can be tested modulo the entire lower step in the
original flag, without choosing representatives in a complement. -/
theorem primaryLink_surjective_iff :
    Function.Surjective (primaryLink hm hs hi hj hlt hu) ↔
      F i.succ ⊓ E ≤ (F j.succ ⊓ E).map D ⊔ F i.castSucc := by
  rw [primaryLink_eq, Subquotient.map_surjective_iff]
  refine ⟨fun h ↦ h.trans (sup_le_sup le_rfl inf_le_left), fun h ↦ ?_⟩
  have hA : (F j.succ ⊓ E).map D ≤ E :=
    map_le_iff_le_comap.mpr ((primary_le_comap hs hj).trans (comap_mono inf_le_right))
  exact (le_inf h inf_le_right).trans (sup_inf_le_assoc_of_le _ hA)

/-- A flag-preserving intertwiner gives a commuting square on the
two primary grades. The scalar labels in the two flags may differ
away from the two endpoints. -/
theorem primaryLink_naturality {N : Type*} [AddCommGroup N] [Module R N]
    {U : Module.End R N} {G : Fin (n + 1) → Submodule R N}
    {c' : Fin n → R} (hm' : Monotone G)
    (hs' : ∀ (i : Fin n) (x : N), x ∈ G i.succ → U x - c' i • x ∈ G i.castSucc)
    (hi' : c' i = μ) (hj' : c' j = μ) (hu' : ∀ k, i < k → k < j → IsUnit (c' k - μ))
    (f : M →ₗ[R] N)
    (hf : U.comp f = f.comp T) (h : ∀ k, F k ≤ (G k).comap f) :
    let h' : ∀ k, F k ⊓ E ≤ (G k ⊓ U.maxGenEigenspace μ).comap f :=
      fun k _ hx ↦ ⟨h k hx.1, mapsTo_genEigenspace_of_comp f hf μ ⊤ hx.2⟩
    (primaryLink hm' hs' hi' hj' hlt hu').comp (Subquotient.map f (h' j.succ) (h' j.castSucc)) =
      (Subquotient.map f (h' i.succ) (h' i.castSucc)).comp (primaryLink hm hs hi hj hlt hu) := by
  intro h'
  rw [primaryLink_eq, primaryLink_eq, ← Subquotient.map_comp, ← Subquotient.map_comp]
  have he : (U - μ • (1 : Module.End R N)).comp f = f.comp (D) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      Module.End.sub_algebraMap_comp_eq_comp_sub_algebraMap hf μ
  congr 1

end Submodule
