/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.BaseChange
public import QPainleve.RingTheory.Flat.ModuleDescent.Canonical.Hom
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-! # Faithfully flat descent of morphisms of ordered ray modules

A linear map upstairs must intertwine the torus action, preserve the
ordered steps and commute with the canonical coactions. The last condition
alone remains to check for a morphism between the extended objects.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti TensorProduct

namespace QPainleve.IntegralTorus.FlaggedRayModule

universe u w s

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {r : ι → ℕ} {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    [Finite ι] (S : Type s) [CommRing S] [Algebra R S]
    {X Y : FlaggedRayModule.{u, w} o h q v t d}

local notation "B" => baseChangeFunctor (o := o) (h := h) (q := q) (v := v) (t := t) (d := d) S
local notation "D" X:arg => ModuleDescent.baseChange R S
  (RayModule.carrier (underlying X))

variable [Module.FaithfullyFlat R S]

instance : (B).Faithful where
  map_injective {X Y} f g hfg := by
    apply hom_ext
    apply RayModule.hom_ext
    have H := congrArg (fun u : (B).obj X ⟶ (B).obj Y ↦ u.val.linear) hfg
    simp only [baseChangeFunctor_map_linear] at H
    exact LinearMap.baseChange_injective H

instance : (B).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    suffices IsIso (forget.map f) from isIso_of_reflects_iso f forget
    change IsIso f.val
    have h := (RayModule.isIso_iff ((B).map f).val).mp (forget.map_isIso ((B).map f))
    rw [baseChangeFunctor_map_linear] at h
    refine (RayModule.isIso_iff _).mpr ⟨?_, fun i n ↦ ?_⟩
    · exact (LinearMap.baseChange_bijective_iff (A := S) (f := f.val.linear)).mp h.1
    · apply Submodule.baseChange_injective (A := S)
      rw [Submodule.baseChange_map]
      have hstep := h.2 i n
      simp only [baseChangeFunctor_obj, baseChange_step] at hstep
      exact hstep

/-- An intertwiner between scalar extensions preserving the ordered flags
descends uniquely precisely when its linear map respects the coactions. -/
theorem existsUnique_map_eq_iff (g : (B).obj X ⟶ (B).obj Y) :
    (∃! f : X ⟶ Y, (B).map f = g) ↔
      (D X).CompatibleHom (D Y) g.val.linear := by
  refine (B).map_injective.existsUnique_iff_exists.trans ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    rw [baseChangeFunctor_map_linear]
    exact ModuleDescent.compatibleHom_baseChange S _
  obtain ⟨e, he, -⟩ := hg.existsUnique_linearMap_baseChange_eq
  have hi := g.val.intertwine
  simp only [baseChangeFunctor_obj, baseChange_action] at hi
  have ha := (intertwines_baseChangeAction_iff X.underlying.action S Y.underlying.action
    LinearMap.baseChange_injective (e := e)).mp (by rw [he]; exact hi)
  have hc (i n j) : Set.MapsTo e (X.stage i n j) (Y.stage i n j) := by
    change X.stage i n j ≤ (Y.stage i n j).comap e
    rw [← map_le_iff_le_comap, ← Submodule.baseChange_le_iff (A := S),
      Submodule.baseChange_map, he]
    have hst := (mem_homSpace_iff _).mp g.property i n j
    simp only [baseChangeFunctor_obj, baseChange_stage] at hst
    exact map_le_iff_le_comap.mpr hst
  let f : X.underlying ⟶ Y.underlying := {
    linear := e
    intertwine := ha
    mapsTo := fun i n ↦ by
      rw [← ((X.flag i).flag n).last, ← ((Y.flag i).flag n).last]
      exact hc i n _ }
  exact ⟨⟨f, (mem_homSpace_iff _).mpr hc⟩, hom_ext (RayModule.hom_ext he)⟩

/-- For an isomorphism upstairs there is no independent compatibility
condition on the inverse. -/
theorem existsUnique_mapIso_eq_iff (g : (B).obj X ≅ (B).obj Y) :
    (∃! e : X ≅ Y, (B).mapIso e = g) ↔
      (D X).CompatibleHom (D Y) g.hom.val.linear := by
  rw [← existsUnique_map_eq_iff, (B).mapIso_injective.existsUnique_iff_exists,
    (B).map_injective.existsUnique_iff_exists]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e.hom, congrArg Iso.hom he⟩, ?_⟩
  rintro ⟨f, hf⟩
  have : IsIso ((B).map f) := hf.symm ▸ g.isIso_hom
  have := isIso_of_reflects_iso f (B)
  exact ⟨asIso f, Iso.ext hf⟩

end QPainleve.IntegralTorus.FlaggedRayModule
