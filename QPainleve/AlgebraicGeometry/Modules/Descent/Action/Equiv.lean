/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Descent.Action.Effective
import QPainleve.AlgebraicGeometry.Modules.Descent.Action.Morphism

/-!
# Classifying actions by their restrictions
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}}
    {f : ∀ j, T j ⟶ Y} {A : Y.Modules} [MonObj A]
    {B : ∀ j, (T j).Modules} [∀ j, MonObj (B j)]
    (a : ∀ j, B j ⟶ (pullback (f j)).obj A) [∀ j, IsMonHom (a j)]
    {D : qcohPseudofunctor.DescentData f}
    {W : QuasicoherentSheaf Y} (e : (qcohPseudofunctor.toDescentData f).obj W ≅ D)

local notation "F[" j "]" => pullback (f j)
local notation "u[" j "]" => qcohPullbackIsoOfToDescentDataIso e j
local notation "G" => ModObj (D := Y.Modules) A (ObjectProperty.FullSubcategory.obj W)
/-- A choice of local actions before imposing the compatibility equation. -/
abbrev LocalActions (B : ∀ j, (T j).Modules) [∀ j, MonObj (B j)]
    (D : qcohPseudofunctor.DescentData f) := ∀ j, ModObj (B j) (descentComponent D j)

local notation "L" => LocalActions B D

/-- Restrict a global action and transfer it through the specified realization. -/
abbrev restrictDescentAction (r : G) : L :=
  fun j ↦ Mod.restrictAction (F[j]) (a j) (u[j]) r

/-- Agreement with a restriction is equivalent to linearity of the local identifications. -/
theorem eq_restrictDescentAction_iff (m : L) (r : G) :
    m = restrictDescentAction a e r ↔ ∀ j,
      ∃ t : descentModule D m j ≅ (Mod.comap (a j)).obj
        (((F[j]).mapMod A).obj { X := W.obj, mod := r }), t.hom.hom = (u[j]).inv := by
  rw [funext_iff]
  exact forall_congr' fun j ↦ Mod.eq_restrictAction_iff_exists_iso (F[j]) (a j) (u[j]) r (m j)

/-- Equality of restricted actions makes the ambient identity linear on the cover.
Epimorphisms of algebras suffice to detect that linearity globally. -/
theorem restrictDescentAction_injective [∀ j, Epi (a j)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y) :
    Function.Injective (restrictDescentAction a e) := by
  intro X X' hm
  have hlin := (isModHom_iff_exists_local f hf a
      (W := ({ X := W.obj, mod := X } : Mod Y.Modules A))
      (Z := ({ X := W.obj, mod := X' } : Mod Y.Modules A)) (𝟙 W.obj)).mpr fun l ↦ by
    obtain ⟨g, hg⟩ := (eq_restrictDescentAction_iff a e _ X).mp rfl l
    obtain ⟨g', hg'⟩ := (eq_restrictDescentAction_iff a e _ X').mp hm l
    refine ⟨g.inv ≫ g'.hom, ?_⟩
    have he : (Mod.forget (B l)).mapIso g = (u[l]).symm := Iso.ext hg
    exact ((pullback (f l)).map_id _).trans (by
      change 𝟙 _ = ((Mod.forget (B l)).mapIso g).inv ≫ g'.hom.hom
      erw [he, hg', Iso.symm_inv, Iso.hom_inv_id])
  apply ModObj.ext
  have he := hlin.smul_hom
  erw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp] at he
  exact he

variable [∀ j, IsIso (a j)]

/-- Global actions give compatible families along any family of base changes. -/
theorem hasDescentActions_restrict (r : G) :
    HasDescentActions a D (restrictDescentAction a e r) := by
  intro i j
  apply (actionsCommute_iff a D _ _ e).mpr
  have t (j : J) := (Mod.eq_restrictAction_iff (F[j]) (a j) (u[j]) r
    (restrictDescentAction a e r j)).mp rfl
  erw [← t i, ← t j]
  exact mapsAgreeOnOverlaps_map f r.smul i j

variable (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

/-- Exactly the compatible actions arise from a unique global action. -/
theorem hasDescentActions_iff_existsUnique_restriction (m : L) :
    HasDescentActions a D m ↔ ∃! r : G, m = restrictDescentAction a e r := by
  simp only [eq_restrictDescentAction_iff]
  exact hasDescentActions_iff_existsUnique a D m hf e

/-- Restriction is a bijection from actions on the realized sheaf to compatible local actions. -/
def descentActionEquiv : G ≃ {m : L // HasDescentActions a D m} :=
  Equiv.ofBijective (fun r ↦ ⟨restrictDescentAction a e r, hasDescentActions_restrict a e r⟩)
    (by
      apply (Function.bijective_iff_existsUnique _).mpr
      rintro ⟨m, hm⟩
      simpa only [Subtype.ext_iff, eq_comm (a := m)] using
        (hasDescentActions_iff_existsUnique_restriction a e hf m).mp hm)

@[simp] theorem descentActionEquiv_apply (r : G) :
    (descentActionEquiv a e hf r).val = restrictDescentAction a e r := by rfl

@[simp] theorem restrictDescentAction_symm (m : {m : L // HasDescentActions a D m}) :
    restrictDescentAction a e ((descentActionEquiv a e hf).symm m) = m.val :=
  congrArg Subtype.val ((descentActionEquiv a e hf).apply_symm_apply m)

end AlgebraicGeometry.Scheme.Modules
