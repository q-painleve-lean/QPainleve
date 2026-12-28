/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.Tower.Fiber
public import TauCeti.CategoryTheory.FiberedCategory.Cleavage

/-!
# Chosen pullbacks along composite projections

First pull the intermediate object back along the given base map.
Pull the top object back along the resulting cartesian arrow. This
constructs a cleavage without choosing any new lifts.
-/

public section

namespace CategoryTheory.Functor.Cleavage

open Fiber

variable {C D S : Type*} [Category* C] [Category* D] [Category* S]
    {p : C ⥤ D} {q : D ⥤ S} [p.IsFibered] (L : p.Cleavage) (K : q.Cleavage)
    {U V : S} (f : U ⟶ V) (Y : Fiber (p ⋙ q) V)

local notation "midLift " f:arg Y:arg => hom K f (Functor.obj (projection p q _) Y)
local notation "asTop " Y:arg =>
  Fiber.mk (p := p) (a := Functor.obj fiberInclusion Y) rfl

/-- Compose two choices of lifts. Only the top projection must be fibred.
The lift formula needs the chosen source object to reduce. -/
@[expose] def tower : (p ⋙ q).Cleavage where
  obj f Y := Fiber.mk (p := p ⋙ q) (a := fiberInclusion.obj (L.obj (midLift f Y) (asTop Y)))
    ((congrArg q.obj (L.obj (midLift f Y) (asTop Y)).property).trans
      (K.obj f ((projection p q _).obj Y)).property)
  hom f Y := L.hom (midLift f Y) (asTop Y)
  isCartesian f Y := IsCartesian.tower p q f (L.hom (midLift f Y) (asTop Y)) (midLift f Y)

/-- After the two pullbacks the carrier is precisely the result of the second lift. -/
@[simp] theorem tower_obj :
    fiberInclusion.obj ((L.tower K).obj f Y) =
      fiberInclusion.obj (L.obj (midLift f Y) (asTop Y)) := by rfl

/-- The arrow of the composite cleavage is the second lift. -/
@[simp] theorem tower_hom : (L.tower K).hom f Y = L.hom (midLift f Y) (asTop Y) := by rfl

/-- The intermediate projection recovers the first pullback. -/
@[simp] theorem projection_tower_obj :
    (projection p q U).obj ((L.tower K).obj f Y) = K.obj f ((projection p q V).obj Y) :=
  fiberInclusion_obj_inj (L.obj (midLift f Y) (asTop Y)).property

/-- The composite lift lies over the chosen intermediate arrow. -/
instance tower_isHomLift : p.IsHomLift (midLift f Y) ((L.tower K).hom f Y) := by
  rw [tower_hom]
  exact (L.isCartesian (midLift f Y) (asTop Y)).toIsHomLift

end CategoryTheory.Functor.Cleavage
