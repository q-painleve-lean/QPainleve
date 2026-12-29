/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Basic
public import QPainleve.Algebra.Colimit.Module.Iterate
public import QPainleve.Algebra.Category.ModuleCat.Pullback
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Inverse images after inverting endomorphisms

The cartesian condition on an inclusion of localized objects amounts
to membership in the original range after applying a power.
-/

public section

open CategoryTheory Module.End Module.End.IterateColimit

universe u

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Ring R]
    {F G : C ⥤ ModuleCat.{u} R} (τ : F ⟶ F) (σ : G ⟶ G)

variable (f : F ⟶ G) (hf : f ≫ σ = τ ≫ f) {X Y : C} (i : Y ⟶ X)

theorem mk_mem_range_iterateColimit_map_iff (n : ℕ) (x : F.obj X) :
    (IterateColimit.mk (τ.app X).hom n x : τ.iterateColimit.obj X) ∈
      LinearMap.range (τ.iterateColimit.map i).hom ↔
      ∃ k : ℕ, ((τ.app X).hom ^ k) x ∈ LinearMap.range (F.map i).hom := by
  rw [iterateColimit_map]
  exact mk_mem_range_map_iff _ _ (F.map i).hom (congrArg ModuleCat.Hom.hom (τ.naturality i)) n x

/-- After localization, an inverse image condition means eventual
containment before localization. Each element may need a different power. -/
theorem range_iterateColimit_map_eq_comap_iff :
    LinearMap.range (τ.iterateColimit.map i).hom =
      (LinearMap.range (σ.iterateColimit.map i).hom).comap
        ((τ.mapIterateColimit σ f hf).app X).hom ↔
      ∀ x, (f.app X).hom x ∈ LinearMap.range (G.map i).hom →
        ∃ k : ℕ, ((τ.app X).hom ^ k) x ∈ LinearMap.range (F.map i).hom := by
  constructor
  · intro h x hx
    apply (τ.mk_mem_range_iterateColimit_map_iff i 0 x).mp
    rw [h]
    have hm := (σ.mk_mem_range_iterateColimit_map_iff i 0 ((f.app X).hom x)).mpr ⟨0, hx⟩
    rw [← τ.mapIterateColimit_app_mk σ f hf X 0 x] at hm
    exact hm
  intro h
  refine le_antisymm ?_ ?_
  · exact LinearMap.range_le_comap_range_of_comp_eq
      (congrArg ModuleCat.Hom.hom ((τ.mapIterateColimit σ f hf).naturality i))
  intro z hz
  rw [Submodule.mem_comap] at hz
  obtain ⟨n, x, rfl⟩ := exists_eq_mk (T := (τ.app X).hom) z
  erw [mapIterateColimit_app_mk, mk_mem_range_iterateColimit_map_iff] at hz
  obtain ⟨m, hm⟩ := hz
  let e := Module.End.commute_pow_left_of_commute
    (show (σ.app X).hom ∘ₗ (f.app X).hom = (f.app X).hom ∘ₗ (τ.app X).hom from
      congrArg ModuleCat.Hom.hom (congr_app hf X)) m
  obtain ⟨k, hk⟩ := h _ ((LinearMap.congr_fun e x) ▸ hm)
  apply (τ.mk_mem_range_iterateColimit_map_iff i n x).mpr
  exact ⟨k + m, by rw [pow_add]; exact hk⟩

theorem mono_iterateColimit_map [Mono (F.map i)] : Mono (τ.iterateColimit.map i) := by
  rw [ModuleCat.mono_iff_injective, iterateColimit_map]
  refine map_injective (F.map i).hom (congrArg ModuleCat.Hom.hom (τ.naturality i)) ?_
  intro x y h
  exact ⟨0, (ModuleCat.mono_iff_injective _).mp inferInstance h⟩

/-- An inclusion into an object satisfying the localized comparison
satisfies it itself exactly when the inverse images agree up to powers. -/
theorem isIso_mapIterateColimit_app_iff_of_mono
    [Mono (F.map i)] [Mono (G.map i)] [IsIso ((τ.mapIterateColimit σ f hf).app X)] :
    IsIso ((τ.mapIterateColimit σ f hf).app Y) ↔
      ∀ x, (f.app X).hom x ∈ LinearMap.range (G.map i).hom →
        ∃ k : ℕ, ((τ.app X).hom ^ k) x ∈ LinearMap.range (F.map i).hom := by
  have := τ.mono_iterateColimit_map i
  have := σ.mono_iterateColimit_map i
  let sq := CommSq.mk ((τ.mapIterateColimit σ f hf).naturality i).symm
  rw [← range_iterateColimit_map_eq_comap_iff τ σ f hf i,
    ← sq.isPullback_iff_range_eq_comap]
  exact ⟨fun _ ↦ IsPullback.of_horiz_isIso sq, fun h ↦ h.isIso_fst_of_isIso⟩

/-- In particular, cartesian subobjects inherit the comparison. -/
theorem isIso_mapIterateColimit_app_of_isPullback
    [Mono (G.map i)] [IsIso ((τ.mapIterateColimit σ f hf).app X)]
    (h : IsPullback (f.app Y) (F.map i) (G.map i) (f.app X)) :
    IsIso ((τ.mapIterateColimit σ f hf).app Y) := by
  have : Mono (F.map i) := h.mono_snd_of_mono
  rw [isIso_mapIterateColimit_app_iff_of_mono τ σ f hf i]
  intro x hx
  rw [(CommSq.mk (f.naturality i).symm).isPullback_iff_range_eq_comap.mp h]
  exact ⟨0, hx⟩

end CategoryTheory.NatTrans
