/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Exact
public import QPainleve.Algebra.Category.ModuleCat.Pullback
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.End.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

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

private theorem pow_apply_of_intertwines {M N : ModuleCat.{u} R}
    {a : M ⟶ M} {b : N ⟶ N} {g : M ⟶ N} (h : g ≫ b = a ≫ g) (k : ℕ) (x : M) :
    (b.hom ^ k) (g.hom x) = g.hom ((a.hom ^ k) x) :=
  Module.End.pow_apply_of_comp_eq (congrArg ModuleCat.Hom.hom h).symm k x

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
  rw [pow_apply_of_intertwines (congr_app hf X)] at hm
  obtain ⟨k, hk⟩ := h _ hm
  apply (τ.mk_mem_range_iterateColimit_map_iff i n x).mpr
  exact ⟨k + m, by rw [pow_add]; exact hk⟩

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

/-- A cartesian square inherits invertibility after localization. Neither vertical map
needs to be injective. -/
theorem isIso_mapIterateColimit_app_of_isPullback
    [IsIso ((τ.mapIterateColimit σ f hf).app X)]
    (h : IsPullback (f.app Y) (F.map i) (G.map i) (f.app X)) :
    IsIso ((τ.mapIterateColimit σ f hf).app Y) := by
  obtain ⟨hinj, hsurj⟩ := (τ.isIso_mapIterateColimit_app_iff σ f hf X).mp inferInstance
  obtain ⟨_, hext, hlift⟩ := (Limits.Types.isPullback_iff _ _ _ _).mp
    (h.map (forget (ModuleCat R)))
  rw [isIso_mapIterateColimit_app_iff]
  constructor
  · intro y hy
    obtain ⟨k, hk⟩ := hinj ((F.map i).hom y)
      ((ConcreteCategory.congr_hom (f.naturality i) y).trans (by
        change (G.map i).hom ((f.app Y).hom y) = 0
        rw [hy, map_zero]))
    refine ⟨k, hext _ _ ⟨?_, ?_⟩⟩
    · change (f.app Y).hom _ = (f.app Y).hom 0
      rw [← pow_apply_of_intertwines (congr_app hf Y), hy, map_zero, map_zero]
    · change (F.map i).hom _ = (F.map i).hom 0
      rw [← pow_apply_of_intertwines (τ.naturality i), hk, map_zero]
  · intro y
    obtain ⟨k, x, hx⟩ := hsurj ((G.map i).hom y)
    rw [pow_apply_of_intertwines (σ.naturality i)] at hx
    obtain ⟨z, hz, _⟩ := hlift (((σ.app Y).hom ^ k) y) x hx.symm
    exact ⟨k, z, hz⟩

end CategoryTheory.NatTrans
