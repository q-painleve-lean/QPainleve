/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Largest subdiagram subject to a bound at one vertex

Intersect the inverse images of the bound along all arrows to the chosen vertex.
Composition makes the resulting submodules into a diagram.
-/

public section

universe u

namespace CategoryTheory

variable {J : Type*} [Category* J] {R : Type*} [Ring R]

/-- A bound on the image at one vertex pulls back along every arrow into it. -/
theorem NatTrans.range_app_le_iInf_comap {X Z : J ⥤ ModuleCat.{u} R} (g : Z ⟶ X)
    {w : J} {S : Submodule R (X.obj w)} (hg : LinearMap.range (g.app w).hom ≤ S) (j : J) :
    LinearMap.range (g.app j).hom ≤ ⨅ f : j ⟶ w, S.comap (X.map f).hom := by
  exact le_iInf fun f ↦ (LinearMap.range_le_comap_range_of_comp_eq
    (congrArg ModuleCat.Hom.hom (g.naturality f).symm)).trans (Submodule.comap_mono hg)

namespace Functor

/-- Precomposition preserves the bounds imposed by all arrows to the chosen vertex. -/
theorem iInf_comap_le_comap_iInf (X : J ⥤ ModuleCat.{u} R) {w j k : J}
    (S : Submodule R (X.obj w)) (a : j ⟶ k) :
    (⨅ f : j ⟶ w, S.comap (X.map f).hom) ≤
      (⨅ g : k ⟶ w, S.comap (X.map g).hom).comap (X.map a).hom := by
  rw [Submodule.comap_iInf]
  refine le_iInf fun g ↦ ?_
  have h := iInf_le (fun f : j ⟶ w ↦ S.comap (X.map f).hom) (a ≫ g)
  rwa [X.map_comp, ModuleCat.hom_comp, Submodule.comap_comp] at h

/-- The identity loop recovers the original bound at the chosen vertex. -/
theorem iInf_comap_end_le (X : J ⥤ ModuleCat.{u} R) {w : J} (S : Submodule R (X.obj w)) :
    (⨅ f : w ⟶ w, S.comap (X.map f).hom) ≤ S := by
  simpa using iInf_le (fun f : w ⟶ w ↦ S.comap (X.map f).hom) (𝟙 w)

/-- The largest subdiagram whose image at `w` lies in `S`. A map factors through
its inclusion exactly when its image at `w` lies in `S`. -/
theorem exists_largest_subdiagram (X : J ⥤ ModuleCat.{u} R) (w : J)
    (S : Submodule R (X.obj w)) :
    ∃ (Y : J ⥤ ModuleCat.{u} R) (i : Y ⟶ X), Mono i ∧
      (∀ j, LinearMap.range (i.app j).hom = ⨅ f : j ⟶ w, S.comap (X.map f).hom) ∧
      (∀ (Z : J ⥤ ModuleCat.{u} R) (g : Z ⟶ X),
        (∃ h : Z ⟶ Y, h ≫ i = g) ↔ LinearMap.range (g.app w).hom ≤ S) := by
  let P (j : J) := ⨅ f : j ⟶ w, S.comap (X.map f).hom
  have stable {j k : J} (a : j ⟶ k) (x : X.obj j) (hx : x ∈ P j) :
      X.map a x ∈ P k := X.iInf_comap_le_comap_iInf S a hx
  let Y : J ⥤ ModuleCat.{u} R :=
    { obj := fun j ↦ ModuleCat.of R (P j)
      map := fun a ↦ ModuleCat.ofHom ((X.map a).hom.restrict (stable a))
      map_id := by
        intro j
        ext x
        exact ConcreteCategory.congr_hom (X.map_id j) x.val
      map_comp := by
        intro j k l a b
        ext x
        exact ConcreteCategory.congr_hom (X.map_comp a b) x.val }
  let i : Y ⟶ X :=
    { app := fun j ↦ ModuleCat.ofHom (P j).subtype
      naturality := by intros; rfl }
  have (j : J) : Mono (i.app j) :=
    (ModuleCat.mono_iff_injective _).mpr (P j).subtype_injective
  refine ⟨Y, i, NatTrans.mono_of_mono_app i, fun j ↦ (P j).range_subtype, fun Z g ↦ ?_⟩
  constructor
  · rintro ⟨h, rfl⟩ _ ⟨x, rfl⟩
    exact X.iInf_comap_end_le S (h.app w x).property
  · intro hg
    refine ⟨{ app := fun j ↦ ModuleCat.ofHom ((g.app j).hom.codRestrict (P j) fun x ↦
                g.range_app_le_iInf_comap hg j (LinearMap.mem_range_self _ x))
              naturality := ?_ }, rfl⟩
    intro j k a
    ext x
    exact g.naturality_apply a x

end Functor

end CategoryTheory
