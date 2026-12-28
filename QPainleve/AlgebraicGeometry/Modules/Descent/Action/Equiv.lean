/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Descent.Action.Effective

/-!
# Classifying actions by their restrictions
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}}
    {f : ∀ j, T j ⟶ Y} {A : Y.Modules} [MonObj A]
    {B : ∀ j, (T j).Modules} [∀ j, MonObj (B j)]
    (a : ∀ j, B j ⟶ (pullback (f j)).obj A) [∀ j, IsMonHom (a j)] [∀ j, IsIso (a j)]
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
  refine forall_congr' fun j ↦ ?_
  exact (Mod.eq_restrictAction_iff (F[j]) (a j) (u[j]) r (m j)).trans
    (Mod.transportActionMap_iff_lift (C := Y.Modules) W.obj (F[j]) (a j)
      (descentModule D m j) (u[j]).symm r)

/-- Global actions give compatible families along any family of base changes. -/
theorem hasDescentActions_restrict (r : G) :
    HasDescentActions a D (restrictDescentAction a e r) := by
  intro i j
  apply (actionsCommute_iff a D _ _ e).mpr
  have t (j : J) := (Mod.eq_restrictAction_iff (F[j]) (a j) (u[j]) r
    (restrictDescentAction a e r j)).mp rfl
  erw [← t i, ← t j]
  exact mapsAgreeOnOverlaps_map f r.smul i j

variable (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y) [A.IsQuasicoherent]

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
      constructor
      · intro r s h
        have u := (hasDescentActions_iff_existsUnique_restriction a e hf _).mp
          (hasDescentActions_restrict a e r)
        exact u.unique rfl (congrArg Subtype.val h)
      · rintro ⟨m, hm⟩
        obtain ⟨r, hr, _⟩ := (hasDescentActions_iff_existsUnique_restriction a e hf m).mp hm
        exact ⟨r, Subtype.ext hr.symm⟩)

@[simp] theorem descentActionEquiv_apply (r : G) :
    (descentActionEquiv a e hf r).val = restrictDescentAction a e r := by rfl

@[simp] theorem restrictDescentAction_symm (m : {m : L // HasDescentActions a D m}) :
    restrictDescentAction a e ((descentActionEquiv a e hf).symm m) = m.val :=
  congrArg Subtype.val ((descentActionEquiv a e hf).apply_symm_apply m)

end AlgebraicGeometry.Scheme.Modules
