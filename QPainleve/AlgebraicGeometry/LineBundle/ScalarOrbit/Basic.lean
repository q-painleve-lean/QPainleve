/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Quotient.ScalarOrbit.Prod
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

/-! # The class modulo scalars and the action on a line -/

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidHom
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {Y : Scheme.{u}}
    (L : C ⥤ Core (InvertibleSheaf Y)) (s : Γ(Y, ⊤)ˣ →* Aut (𝟭 C))

local notation "a" g:arg X:arg => NatTrans.app (Iso.hom (Aut.asIso (s g))) X
local notation "Q" => Quotient.functor (scalarOrbit s)
local notation "U" =>
  Core.inclusion (InvertibleSheaf Y) ⋙ ObjectProperty.ι (SheafOfModules.isInvertible Y)

/-- A line-valued functor has weight one if each scalar acts by the same
unit on the underlying line bundle. -/
def HasWeightOne : Prop :=
  ∀ (X : C) (g : Γ(Y, ⊤)ˣ), (L.map (a g X)).iso.hom.hom =
    globalSectionsSmul (L.obj X).of.obj g

variable {L s}

/-- Weight one is tested on the underlying morphisms of line bundles. -/
theorem hasWeightOne_iff : L.HasWeightOne s ↔
    ∀ (X : C) (g : Γ(Y, ⊤)ˣ), (L.map (a g X)).iso.hom.hom =
      globalSectionsSmul (L.obj X).of.obj g := by rfl

/-- A weight-one functor sends a scalar to multiplication by the same unit. -/
@[simp] theorem HasWeightOne.map_scalar (h : L.HasWeightOne s) (X : C) (g : Γ(Y, ⊤)ˣ) :
    (L.map (a g X)).iso.hom.hom = globalSectionsSmul (L.obj X).of.obj g :=
  hasWeightOne_iff.mp h X g

/-- A prescribed line isomorphism picks out exactly one scalar in each orbit. -/
theorem HasWeightOne.existsUnique_map_eq (h : L.HasWeightOne s) {X Z : C}
    (f : X ⟶ Z) (e : L.obj X ⟶ L.obj Z) :
    ∃! g, L.map (f ≫ a g Z) = e := by
  let _ : SheafOfModules.isInvertible Y ((U).obj (L.obj Z)) := (L.obj Z).of.property
  refine (existsUnique_congr ?_).mp
    (existsUnique_comp_globalSectionsSmul_eq ((U).obj (L.obj Z))
    ((SheafOfModules.isInvertible Y).ι.mapIso (L.map f).iso)
    ((SheafOfModules.isInvertible Y).ι.mapIso e.iso))
  intro g
  rw [← (U).map_injective_iff, Functor.map_comp, Functor.map_comp]
  change _ ↔ (L.map f).iso.hom.hom ≫ (L.map (a g Z)).iso.hom.hom = e.iso.hom.hom
  rw [h.map_scalar Z g]
  rfl

/-- Recording both the scalar class and the map of lines recovers
the original arrow, with no choice of trivialization. -/
def HasWeightOne.fullyFaithfulProd' (h : L.HasWeightOne s) :
    ((Q).prod' L).FullyFaithful :=
  have : ((Q).prod' L).Full :=
    (full_prod'_scalarOrbit_iff s L).mpr fun f e ↦ (h.existsUnique_map_eq f e).exists
  have : ((Q).prod' L).Faithful :=
    (faithful_prod'_scalarOrbit_iff s L).mpr fun f g hg ↦ by
      have he : g = 1 := (h.existsUnique_map_eq f _).unique hg (by simp)
      simp [he]
  .ofFullyFaithful _

end CategoryTheory.Functor
