/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Generation
public import QPainleve.ToricQConnection.Filtration.Opposite.Sum
import QPainleve.Algebra.Module.Submodule.Invariant.Basic
import TauCeti.Logic.Function.Extend

/-!
# Loss at opposite cuts in stable modules

In a stable module of positive index, containing a whole matching
intersection forces an invariant submodule to be the whole module.
-/

public section

open Module Submodule Function

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {v : ι → N}

variable {K M : Type*} [Field K] {q : Kˣ} [AddCommGroup M] [Module K M]
    {a : OrientedTorus o h q →ₐ[K] Module.End K M} {P : ι → ℤ → Submodule K M}
    (hv : Injective v) (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hs : IsIndexStable (fun c ↦ a c) (fun i ↦ P i 0))
    [FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    (hi : 0 < (filtrationDiagonal P 0).index)
    {u : N} {m : Dual ℤ N} (hm : m u = 1)
    (hex : ∀ i, v i = u ∨ v i = -u → ⨆ j, P i j = ⊤)
    {r s : ℤ} (hle : r + s ≤ 0) {S : Submodule K M} (hS : ∀ c, S ∈ (a c).invtSubmodule)

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

include hv ha he hs hi hm hex hle hS

/-- At positive index, an invariant submodule is the whole stable module
exactly when it contains one matching intersection. Only the two chosen
rows need to be exhaustive, and either may be absent. -/
theorem eq_top_iff_inf_opposite_le : S = ⊤ ↔ F u r ⊓ F (-u) s ≤ S := by
  have hex' (w : N) : w = u ∨ w = -u → ⨆ j, F w j = ⊤ :=
    Function.extend_mem (u := P) (S := fun w ↦ {g | w = u ∨ w = -u → ⨆ j, g j = ⊤}) v hex
      (v := fun _ ↦ ⊤) (fun _ _ ↦ by simp) w
  have ha' (w : N) : Antitone (F w) :=
    Function.extend_mem (S := fun _ ↦ {g | Antitone g}) v ha (v := fun _ ↦ ⊤)
      (fun _ _ _ _ ↦ le_rfl) w
  have htop : map₂ a.toLinearMap ⊤ (F u r ⊓ F (-u) s) = ⊤ :=
    map₂_top_inf_opposite_eq_top (isRayEquivariant_extend he u) (isRayEquivariant_extend he (-u))
      (ha' u) (ha' (-u)) hm r s
      (fun j ↦ sup_opposite_eq_top hv ha he hs hi u (by omega))
      (hex' u (.inl rfl)) (hex' (-u) (.inr rfl))
  refine ⟨fun h ↦ h.symm ▸ le_top, fun h ↦ top_unique ?_⟩
  exact htop.ge.trans ((a.isLeast_map₂_top _).2 ⟨hS, h⟩)

/-- Every proper invariant submodule with finite loss in the full
intersection loses at least one dimension there. -/
theorem one_le_finrank_subquotient_inf_opposite
    [FiniteDimensional K ((F u r ⊓ F (-u) s).Subquotient S)] (hne : S ≠ ⊤) :
    1 ≤ finrank K ((F u r ⊓ F (-u) s).Subquotient S) := by
  have ht := (eq_top_iff_inf_opposite_le hv ha he hs hi hm hex hle hS).not.mp hne
  rw [← Subquotient.subsingleton_iff, not_subsingleton_iff_nontrivial] at ht
  exact finrank_pos

end QPainleve.IntegralTorus
