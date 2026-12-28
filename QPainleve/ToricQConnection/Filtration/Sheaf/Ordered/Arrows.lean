/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Basic

/-! # Isomorphisms of ordered filtrations -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Subobject

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ}
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace RayDiagram

variable {X Z : RayDiagram n A} (f : X ⟶ Z)

@[simp] theorem map_filtration (i : I) (k : ℤ) :
    mapIsoToOrderIso ((Mod.forget A).mapIso f.iso) (filtration X i k) = filtration Z i k := by
  rw [filtration_def, filtration_def]
  exact f.map_step _ _

@[simp] theorem map_flag (i : I) (r : Fin (n i + 1)) :
    mapIsoToOrderIso ((Mod.forget A).mapIso f.iso) (flag X i r) = flag Z i r := by
  rw [flag_def, flag_def]
  exact f.map_step _ _

end RayDiagram

/-- All the ordered conditions are invariant under labelled module isomorphisms. -/
theorem IsOrdered.map {X Z : RayDiagram n A} (h : IsOrdered j w b t d X) (f : X ⟶ Z) :
    IsOrdered j w b t d Z := by
  let e := (Mod.forget A).mapIso f.iso
  have he : filtration Z = fun i k ↦ mapIsoToOrderIso e (filtration X i k) :=
    funext fun i ↦ funext fun k ↦ (map_filtration f i k).symm
  refine ⟨(SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso e h.quasi,
    he.symm ▸ h.steps.mapIso e, he.symm ▸ h.separated.mapIso e, ?_, ?_⟩
  · intro m i k
    rw [he]
    exact (Action.actionImage_iso f.iso (j m) (filtration X i k)).trans
      (congrArg (mapIsoToOrderIso e) (h.homogeneous m i k))
  · intro i
    have hl : flag Z i = mapIsoToOrderIso e ∘ flag X i :=
      funext fun r ↦ (map_flag f i r).symm
    rw [hl, he]
    exact (h.flags i).mapIso e (Action.operator_hom f.iso.hom (b i))

instance : ObjectProperty.IsClosedUnderIsomorphisms (IsOrdered j w b t d) where
  of_iso f h := h.map f.hom

namespace Ordered

variable {X Z : Ordered j w b t d}

/-- A module isomorphism lifts uniquely precisely when it identifies
the integer filtrations and each of the finite chains. -/
theorem existsUnique_hom_iff (g : X.obj.W ≅ Z.obj.W) :
    (∃! a : X ⟶ Z, a.hom.iso = g) ↔
      (∀ i k, mapIsoToOrderIso ((Mod.forget A).mapIso g)
        (filtration X.obj i k) = filtration Z.obj i k) ∧
      (∀ i r, mapIsoToOrderIso ((Mod.forget A).mapIso g) (flag X.obj i r) = flag Z.obj i r) := by
  constructor
  · rintro ⟨f, rfl, _⟩
    exact ⟨map_filtration f.hom, map_flag f.hom⟩
  · rintro ⟨hp, hl⟩
    refine ⟨ObjectProperty.homMk ⟨g, ?_⟩, rfl, fun a ha ↦
      ObjectProperty.hom_ext _ (Labelled.hom_ext ha)⟩
    rintro (⟨i, k⟩ | ⟨i, r⟩) ⟨⟩
    · simpa only [filtration_def] using hp i k
    · simpa only [flag_def] using hl i r

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
