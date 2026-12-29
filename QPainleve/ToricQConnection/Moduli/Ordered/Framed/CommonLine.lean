/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.Intersection
public import QPainleve.ToricQConnection.Moduli.Ordered.CommonLine

/-! # The relative common line and the fibrewise frame splitting -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti (IsPrimitive)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) [Fintype (Set.range v)]

open QPainleve.CharacterTorus.Period

local notation "B" => centerScheme k v d ∅
local notation "F" => chartFunctor k o v d ∅
local notation "P" => framedStable k o v d s
local notation "O" U:arg => LocallyDiscrete.mk (op U)

open Bicategory
open scoped Pseudofunctor.StrongTrans

local notation "ranks" => fun i ↦ Int.toNat (d.val i)
local notation "S" => baseScheme k o v d ∅

/-- Stable ordered modules with epic zero diagonal over the full framed parameter
scheme, retaining all pullback comparisons. -/
abbrev framedStableEpiAtZeroFamily : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
  (F).op.toPseudofunctor.comp (stableEpiAtZeroOver k o v d ∅ s (ranks))

local notation "Z" => framedStableEpiAtZeroFamily k o v d s

/-- Inclusion into the family of stable ordered diagrams. -/
abbrev framedStableEpiAtZeroInclusion : Z ⟶ P :=
  (F).op.toPseudofunctor.whiskerLeft (stableEpiAtZeroInclusion k o v d ∅ s (ranks))

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)

/-- The relative intersection line on the framed base. Its fibre is taken in
the groupoid of lines on the test scheme. -/
abbrev framedStableCommonLine :
    Z ⟶ (F).op.toPseudofunctor.comp (linesOn S).fullsubcategory.core :=
  (F).op.toPseudofunctor.whiskerLeft (stableCommonLine k o v d ∅ s (ranks) hv)

local notation "L" => framedStableCommonLine k o v d s hv
local notation "lin" => framedStableEpiAtZero_isInvertible k o v d s hv
local notation "eqv" => framedStableEpiAtZeroFrameEquivalence k o v d s hv

/-- The component functor is exactly the zero-line functor in the frame splitting. -/
theorem framedStableCommonLine_app_toFunctor (U : Over B) :
    ((L).app (O U)).toFunctor = StableOrdered.zeroLine (lin U) := by
  exact commonLine_app_toFunctor.{0, 0} _ (stableEpiAtZeroOver_window k o v d ∅ s (ranks) hv)
    ((F).obj U)

/-- The second coordinate of the inverse equivalence is the component of the
relative common line, naturally in all isomorphisms of stable diagrams. -/
def framedStableCommonLineInverseIso (U : Over B) :
    (eqv U).inverse ⋙ CategoryTheory.Prod.snd _ _ ≅ ((L).app (O U)).toFunctor :=
  StableOrdered.frameInverseLineIso (lin U) ≪≫
    eqToIso (framedStableCommonLine_app_toFunctor k o v d s hv U).symm

local notation "cmp" => framedStableCommonLineInverseIso k o v d s hv
local notation "h" => framedStableCommonLine_app_toFunctor k o v d s hv

@[simp]
theorem framedStableCommonLineInverseIso_hom_app (U : Over B) (M : (Z).obj (O U)) :
    (cmp U).hom.app M = (StableOrdered.frameInverseLineIso (lin U)).hom.app M ≫
      eqToHom (CategoryTheory.Functor.congr_obj (h U).symm M) := by
  exact congrArg ((StableOrdered.frameInverseLineIso (lin U)).hom.app M ≫ ·)
    (eqToHom_app (h U).symm M)

@[simp]
theorem framedStableCommonLineInverseIso_inv_app (U : Over B) (M : (Z).obj (O U)) :
    (cmp U).inv.app M = eqToHom (CategoryTheory.Functor.congr_obj (h U) M) ≫
      (StableOrdered.frameInverseLineIso (lin U)).inv.app M := by
  exact congrArg (· ≫ (StableOrdered.frameInverseLineIso (lin U)).inv.app M)
    (eqToHom_app (h U) M)

end QPainleve.ToricQConnection.configurationStack
