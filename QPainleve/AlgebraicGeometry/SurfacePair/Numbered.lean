/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.CycleAction
public import QPainleve.AlgebraicGeometry.SurfacePair.Basic

/-!
# Numbered nodal boundaries and their image cycles
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace QPainleve

variable (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]

local notation "S" => Spec (CommRingCat.of k)

open SurfacePair

/-- A surface pair whose nodal boundary has numbered components and branches. -/
structure NumberedSurfacePair extends SurfacePair k where
  /-- The boundary is a prestable curve. -/
  [prestable : PrestableFamily (toSurfacePair.boundary ↘ S)]
  /-- Numbered components, nodes, and branch orders of the unmarked boundary. -/
  cycle : Scheme.NodalCycleNumbering (k := k) (X := toSurfacePair.boundary)
    (Empty.elim : Empty → (toSurfacePair.boundary ↘ S).smoothLocus) n

namespace NumberedSurfacePair

attribute [instance] prestable

open Scheme

variable {k n} (P : NumberedSurfacePair k n)

/-- Reverse the boundary orientation, keeping component zero fixed. -/
@[expose, simps toSurfacePair cycle]
def reverse : NumberedSurfacePair k n := { P with cycle := P.cycle.reverse }

@[simp] theorem reverse_reverse : P.reverse.reverse = P :=
  congrArg (fun c ↦ { P with cycle := c }) P.cycle.reverse_reverse

/-- The cycle numbering transported to the subscheme cut out by the boundary ideal. -/
def imageCycle :
    NodalCycleNumbering (Empty.elim : Empty → (P.boundaryIdeal.subscheme ↘ S).smoothLocus) n :=
  P.boundaryImageIso.mapNodalCycleNumbering P.cycle

/-- Compute the transported numbering using the canonical isomorphism onto the image. -/
theorem imageCycle_def : P.imageCycle =
    P.boundaryImageIso.mapNodalCycleNumbering P.cycle := (rfl)

/-- Transport to the boundary subscheme preserves the numbered branches. -/
@[simp]
theorem boundaryCycleAction_boundaryImageIso :
    P.boundaryImageIso.boundaryCycleAction P.cycle (imageCycle P) = 1 := by
  exact P.boundaryImageIso.boundaryCycleAction_mapNodalCycleNumbering P.cycle

variable {P} {Q : NumberedSurfacePair k n}

/-- Transport to the image subschemes preserves the entire action on the numbered branches. -/
@[simp]
theorem imagePairIso_boundaryAction (e : P.pair ≅ Q.pair) :
    (imagePairIso e).boundaryCycleAction P.imageCycle Q.imageCycle =
      (boundaryIso e).boundaryCycleAction P.cycle Q.cycle := by
  let : (P.boundaryImageIso ≪≫ imagePairIso e).hom.IsOver S :=
    inferInstanceAs ((P.boundaryImageIso.hom ≫ (imagePairIso e).hom).IsOver S)
  let : (boundaryIso e ≪≫ Q.boundaryImageIso).hom.IsOver S :=
    inferInstanceAs (((boundaryIso e).hom ≫ Q.boundaryImageIso.hom).IsOver S)
  have h := (P.boundaryImageIso ≪≫ imagePairIso e).boundaryCycleAction_congr
    P.cycle Q.imageCycle _ (boundaryImageIso_trans_imagePairIso e)
  rwa [Iso.boundaryCycleAction_trans _ _ P.imageCycle,
    Iso.boundaryCycleAction_trans (boundaryIso e) _ Q.cycle,
    boundaryCycleAction_boundaryImageIso, boundaryCycleAction_boundaryImageIso, one_mul,
    mul_one] at h

end NumberedSurfacePair

end QPainleve
