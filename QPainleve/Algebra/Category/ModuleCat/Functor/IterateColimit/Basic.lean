/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Colimit.Module.Iterate
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Inverting an endomorphism of a module-valued functor

The modules and endomorphisms vary together over the source category.
All stages of the direct system map naturally into its colimit. A
transformation commuting with the endomorphisms descends to these colimits.
-/

public noncomputable section

open CategoryTheory Module.End Module.End.IterateColimit

universe u

namespace ModuleCat

variable {R : Type*} [Ring R] {M N : ModuleCat.{u} R}
    (T : M ⟶ M) (S : N ⟶ N) (f : M ⟶ N) (hf : f ≫ S = T ≫ f)

/-- Send an intertwining morphism of bundled modules to the induced morphism
on iterate colimits. This is used for both reindexing and transformation components. -/
def mapIterateColimit : ModuleCat.of R (IterateColimit T.hom) ⟶
    ModuleCat.of R (IterateColimit S.hom) :=
  ofHom (map T.hom S.hom f.hom (congrArg ModuleCat.Hom.hom hf))

@[simp] theorem mapIterateColimit_hom :
    (mapIterateColimit T S f hf).hom =
      map T.hom S.hom f.hom (congrArg ModuleCat.Hom.hom hf) := (rfl)

end ModuleCat

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Ring R]
    {F G H : C ⥤ ModuleCat.{u} R} (τ : F ⟶ F) (σ : G ⟶ G) (ρ : H ⟶ H)

/-- Invert a natural endomorphism pointwise.
Use `iterateColimit_map` for the action on arrows. -/
@[expose] def iterateColimit : C ⥤ ModuleCat.{u} R where
  obj X := ModuleCat.of R (IterateColimit (τ.app X).hom)
  map {X Y} f := ModuleCat.mapIterateColimit (τ.app X) (τ.app Y) (F.map f) (τ.naturality f)
  map_id X := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.mapIterateColimit_hom, F.map_id, ModuleCat.hom_id, map_id]
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.mapIterateColimit_hom, F.map_comp, ModuleCat.hom_comp]
    exact IterateColimit.map_comp _ (congrArg ModuleCat.Hom.hom (τ.naturality f))
      _ (congrArg ModuleCat.Hom.hom (τ.naturality g))

theorem iterateColimit_obj (X : C) :
    τ.iterateColimit.obj X = ModuleCat.of R (IterateColimit (τ.app X).hom) := rfl

theorem iterateColimit_map {X Y : C} (f : X ⟶ Y) :
    τ.iterateColimit.map f = ModuleCat.ofHom
      (map (τ.app X).hom (τ.app Y).hom (F.map f).hom
        (congrArg ModuleCat.Hom.hom (τ.naturality f))) := (rfl)

@[simp] theorem iterateColimit_map_mk {X Y : C} (f : X ⟶ Y) (n : ℕ) (x : F.obj X) :
    (τ.iterateColimit.map f).hom (IterateColimit.mk (τ.app X).hom n x) =
      IterateColimit.mk (τ.app Y).hom n ((F.map f).hom x) :=
  IterateColimit.map_mk _ (congrArg ModuleCat.Hom.hom (τ.naturality f)) n x

@[simp] theorem iterateColimit_map_of {X Y : C} (f : X ⟶ Y) (x : F.obj X) :
    (τ.iterateColimit.map f).hom (IterateColimit.of (τ.app X).hom x) =
      IterateColimit.of (τ.app Y).hom ((F.map f).hom x) := by
  simpa only [mk_zero] using
    τ.iterateColimit_map_mk f 0 x

theorem mono_iterateColimit_map {X Y : C} (i : Y ⟶ X) [Mono (F.map i)] :
    Mono (τ.iterateColimit.map i) := by
  rw [ModuleCat.mono_iff_injective, iterateColimit_map]
  refine map_injective (F.map i).hom (congrArg ModuleCat.Hom.hom (τ.naturality i)) ?_
  intro x y h
  exact ⟨0, (ModuleCat.mono_iff_injective _).mp inferInstance h⟩

theorem epi_iterateColimit_map {X Y : C} (i : Y ⟶ X) [Epi (F.map i)] :
    Epi (τ.iterateColimit.map i) := by
  rw [ModuleCat.epi_iff_surjective, iterateColimit_map]
  refine map_surjective (F.map i).hom (congrArg ModuleCat.Hom.hom (τ.naturality i)) ?_
  intro y
  exact ⟨0, (ModuleCat.epi_iff_surjective _).mp inferInstance y⟩

instance [Limits.HasZeroMorphisms C] [F.PreservesZeroMorphisms] :
    τ.iterateColimit.PreservesZeroMorphisms where
  map_zero X Y := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨n, x, rfl⟩ := exists_eq_mk (T := (τ.app X).hom) z
    rw [iterateColimit_map_mk, F.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply,
      map_zero, ModuleCat.hom_zero]
    rfl

instance [Preadditive C] [F.Additive] : τ.iterateColimit.Additive where
  map_add {X Y} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rw [ModuleCat.hom_add, LinearMap.add_apply]
    obtain ⟨n, x, rfl⟩ := exists_eq_mk (T := (τ.app X).hom) z
    rw [iterateColimit_map_mk,
      iterateColimit_map_mk, iterateColimit_map_mk, F.map_add, ModuleCat.hom_add,
      LinearMap.add_apply, map_add]
    rfl

/-- The structure map from the `n`th stage to the localized functor. -/
def iterateColimitι (n : ℕ) : F ⟶ τ.iterateColimit where
  app X := ModuleCat.ofHom (IterateColimit.mk (τ.app X).hom n)
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (τ.iterateColimit_map_mk f n x).symm

@[simp] theorem iterateColimitι_app (n : ℕ) (X : C) :
    (τ.iterateColimitι n).app X = ModuleCat.ofHom (IterateColimit.mk (τ.app X).hom n) :=
  (rfl)

@[reassoc (attr := simp)] theorem comp_iterateColimitι_succ (n : ℕ) :
    τ ≫ τ.iterateColimitι (n + 1) = τ.iterateColimitι n := by
  ext X x
  exact mk_succ_apply n x

section Desc

variable (g : ℕ → (F ⟶ G)) (hg : ∀ n, τ ≫ g (n + 1) = g n)

/-- Descend compatible maps from all stages to a natural transformation. -/
def iterateColimitDesc : τ.iterateColimit ⟶ G where
  app X := ModuleCat.ofHom (IterateColimit.lift (τ.app X).hom (fun n ↦ ((g n).app X).hom)
    (fun n x ↦ ConcreteCategory.congr_hom (congr_app (hg n) X) x))
  naturality X Y f := by
    dsimp only [iterateColimit, ModuleCat.mapIterateColimit]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨n, x, rfl⟩ := exists_eq_mk (T := (τ.app X).hom) z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      IterateColimit.map_mk, lift_mk]
    exact ConcreteCategory.congr_hom ((g n).naturality f) x

@[simp] theorem iterateColimitDesc_app_mk (X : C) (n : ℕ) (x : F.obj X) :
    ((τ.iterateColimitDesc g hg).app X).hom (IterateColimit.mk (τ.app X).hom n x) =
      ((g n).app X).hom x :=
  lift_mk (fun m ↦ ((g m).app X).hom)
    (fun m y ↦ ConcreteCategory.congr_hom (congr_app (hg m) X) y) n x

@[simp] theorem iterateColimitDesc_app_of (X : C) (x : F.obj X) :
    ((τ.iterateColimitDesc g hg).app X).hom (IterateColimit.of (τ.app X).hom x) =
      ((g 0).app X).hom x := by
  simpa only [mk_zero] using
    τ.iterateColimitDesc_app_mk g hg X 0 x

@[reassoc (attr := simp)] theorem iterateColimitι_iterateColimitDesc (n : ℕ) :
    τ.iterateColimitι n ≫ τ.iterateColimitDesc g hg = g n := by
  ext X x
  exact τ.iterateColimitDesc_app_mk g hg X n x

end Desc

variable (f : F ⟶ G) (hf : f ≫ σ = τ ≫ f)

/-- A morphism compatible with the endomorphisms induces a map after inversion. -/
def mapIterateColimit : τ.iterateColimit ⟶ σ.iterateColimit where
  app X := ModuleCat.mapIterateColimit (τ.app X) (σ.app X) (f.app X) (congr_app hf X)
  naturality X Y g := by
    dsimp only [iterateColimit, ModuleCat.mapIterateColimit]
    apply ModuleCat.hom_ext
    ext n x
    simp only [ModuleCat.hom_ofHom, IterateColimit.map_mk, LinearMap.comp_apply, ModuleCat.hom_comp]
    exact congrArg (IterateColimit.mk (σ.app Y).hom n)
      (ConcreteCategory.congr_hom (f.naturality g) x)

theorem mapIterateColimit_app (X : C) :
    (τ.mapIterateColimit σ f hf).app X = ModuleCat.ofHom
      (map (τ.app X).hom (σ.app X).hom (f.app X).hom
        (congrArg ModuleCat.Hom.hom (congr_app hf X))) :=
  (rfl)

@[simp] theorem mapIterateColimit_app_mk (X : C) (n : ℕ) (x : F.obj X) :
    ((τ.mapIterateColimit σ f hf).app X).hom (IterateColimit.mk (τ.app X).hom n x) =
      IterateColimit.mk (σ.app X).hom n ((f.app X).hom x) := by
  rw [mapIterateColimit_app]
  exact IterateColimit.map_mk _ (congrArg ModuleCat.Hom.hom (congr_app hf X)) n x

@[simp] theorem mapIterateColimit_app_of (X : C) (x : F.obj X) :
    ((τ.mapIterateColimit σ f hf).app X).hom (IterateColimit.of (τ.app X).hom x) =
      IterateColimit.of (σ.app X).hom ((f.app X).hom x) := by
  simpa only [mk_zero] using
    τ.mapIterateColimit_app_mk σ f hf X 0 x

@[reassoc (attr := simp)] theorem iterateColimitι_mapIterateColimit (n : ℕ) :
    τ.iterateColimitι n ≫ τ.mapIterateColimit σ f hf = f ≫ σ.iterateColimitι n := by
  ext X x
  exact τ.mapIterateColimit_app_mk σ f hf X n x

/-- A natural transformation out of the localization is determined by
its composites with the structure maps. -/
@[ext] theorem iterateColimit_hom_ext {α β : τ.iterateColimit ⟶ G}
    (h : ∀ n : ℕ, τ.iterateColimitι n ≫ α = τ.iterateColimitι n ≫ β) : α = β := by
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  apply IterateColimit.hom_ext
  intro n
  have he := congr_app (h n) X
  rw [comp_app, comp_app, iterateColimitι_app] at he
  exact congrArg ModuleCat.Hom.hom he

@[simp] theorem mapIterateColimit_id :
    τ.mapIterateColimit τ (𝟙 F) (by simp) = 𝟙 τ.iterateColimit := by
  apply τ.iterateColimit_hom_ext
  intro n
  simp

theorem mapIterateColimit_comp (g : G ⟶ H) (hg : g ≫ ρ = σ ≫ g) :
    τ.mapIterateColimit ρ (f ≫ g) (by rw [Category.assoc, hg, ← Category.assoc, hf,
      Category.assoc]) =
    τ.mapIterateColimit σ f hf ≫ σ.mapIterateColimit ρ g hg := by
  apply τ.iterateColimit_hom_ext
  intro n
  simp

end CategoryTheory.NatTrans
