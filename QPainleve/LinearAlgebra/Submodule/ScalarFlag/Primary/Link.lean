/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Primary.Consecutive
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic

/-! # Kernel and image tests for the map between consecutive primary grades -/

public section

namespace Monotone

open Submodule Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : Module.End R M} {μ : R}

local notation "D" => T - μ • (1 : Module.End R M)
local notation "E" => T.maxGenEigenspace μ

variable {n : ℕ} {c : Fin n → R} {F : Fin (n + 1) → Submodule R M}
    (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)

include hm hs

variable {i j : Fin n} (hi : c i = μ) (hj : c j = μ) (hlt : i < j)
    (hu : ∀ k : Fin n, i < k → k < j → F k.succ ≠ F k.castSucc → IsUnit (c k - μ))

include hi hj hlt hu

/-- Injectivity requires every primary vector whose image falls below
the earlier occurrence to lie at the intervening stage. -/
theorem primaryLink_injective_iff :
    Function.Injective (hm.primaryLink hs hi hj hlt hu) ↔
      (F j.succ ⊓ E) ⊓ (F i.castSucc).comap D ≤ F i.succ := by
  rw [primaryLink_eq, Subquotient.map_injective_iff]
  constructor
  · intro h x hx
    have he := QPainleve.primary_le_comap hs hj hx.1
    have hy := h (show x ∈ (F j.succ ⊓ E) ⊓ (F i.castSucc ⊓ E).comap D from
      ⟨hx.1, hx.2, he.2⟩)
    rw [hm.primary_gap hs hlt hu] at hy
    exact hy.1
  · intro h x hx
    rw [hm.primary_gap hs hlt hu]
    exact ⟨h ⟨hx.1, hx.2.1⟩, hx.1.2⟩

/-- Surjectivity can be tested modulo the entire lower step in the
original flag, without choosing representatives in a complement. -/
theorem primaryLink_surjective_iff :
    Function.Surjective (hm.primaryLink hs hi hj hlt hu) ↔
      F i.succ ⊓ E ≤ (F j.succ ⊓ E).map D ⊔ F i.castSucc := by
  rw [primaryLink_eq, Subquotient.map_surjective_iff]
  refine ⟨fun h ↦ h.trans (sup_le_sup le_rfl inf_le_left), fun h ↦ ?_⟩
  have hA : (F j.succ ⊓ E).map D ≤ E :=
    map_le_iff_le_comap.mpr ((QPainleve.primary_le_comap hs hj).trans (comap_mono inf_le_right))
  exact (le_inf h inf_le_right).trans (sup_inf_le_assoc_of_le _ hA)

/-- An intertwiner induces a commutative square on the two primary grades
when it respects their three distinct primary stages. The flags can have different lengths
and the two occurrences can have different indices. -/
theorem primaryLink_naturality {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    {σ : R →+* S}
    {U : Module.End S N} {m : ℕ} {G : Fin (m + 1) → Submodule S N}
    {c' : Fin m → S} (hm' : Monotone G)
    (hs' : ∀ (k : Fin m) (x : N), x ∈ G k.succ → U x - c' k • x ∈ G k.castSucc)
    {i' j' : Fin m} (hi' : c' i' = σ μ) (hj' : c' j' = σ μ)
    (hlt' : i' < j')
    (hu' : ∀ k : Fin m, i' < k → k < j' → G k.succ ≠ G k.castSucc → IsUnit (c' k - σ μ))
    (f : M →ₛₗ[σ] N) (hf : U.comp f = f.comp T)
    (hjs : F j.succ ⊓ E ≤ (G j'.succ ⊓ U.maxGenEigenspace (σ μ)).comap f)
    (his : F i.succ ⊓ E ≤ (G i'.succ ⊓ U.maxGenEigenspace (σ μ)).comap f)
    (hic : F i.castSucc ⊓ E ≤ (G i'.castSucc ⊓ U.maxGenEigenspace (σ μ)).comap f) :
    (hm'.primaryLink hs' hi' hj' hlt' hu').comp (Subquotient.mapₛₗ f hjs (by
        rw [hm.primary_gap hs hlt hu, hm'.primary_gap hs' hlt' hu']
        exact his)) =
      (Subquotient.mapₛₗ f his hic).comp (hm.primaryLink hs hi hj hlt hu) := by
  ext x
  simp only [LinearMap.comp_apply, mkQ_apply, Subquotient.mapₛₗ_mk, primaryLink_mk]
  congr 1
  apply Subtype.ext
  exact (show U (f x.val) - σ μ • f x.val = f (T x.val - μ • x.val) by
    rw [map_sub, f.map_smulₛₗ, show U (f x.val) = f (T x.val) from LinearMap.congr_fun hf x.val])

end Monotone
