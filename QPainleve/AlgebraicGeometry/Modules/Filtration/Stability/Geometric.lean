/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Sections
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Index stability on every geometric fibre -/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] {I : Type*}
    (W : Mod Y.Modules A) (P : I → Subobject W.X)

/-- Geometric index stability of the specified steps. At each geometric
point take the image steps after pullback and the full algebra of fibre
sections. The test includes finiteness of both defects of each nonzero
proper invariant subspace. -/
def GeometricallyIndexStable : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
    IsStableOn (K := K) (moduleSpecΓFunctor (R := .of K))
      (((pullback x).mapMod A).obj W) (fun i ↦ pulled x (P i))

theorem geometricallyIndexStable_iff : GeometricallyIndexStable W P ↔
    ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      IsStableOn (K := K) (moduleSpecΓFunctor (R := .of K))
        (((pullback x).mapMod A).obj W) (fun i ↦ pulled x (P i)) := by rfl

variable {W P} {Z : Mod Y.Modules A}

/-- An isomorphism identifying the labelled steps preserves and reflects
index stability on all geometric fibres. -/
theorem GeometricallyIndexStable.mapIso_iff {Q : I → Subobject Z.X} (e : W ≅ Z)
    (hP : ∀ i, Subobject.mapIsoToOrderIso
      (id (α := W.X ≅ Z.X) ((Mod.forget A).mapIso e)) (P i) = Q i) :
    GeometricallyIndexStable W P ↔ GeometricallyIndexStable Z Q := by
  simp only [geometricallyIndexStable_iff]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  apply IsStableOn.mapIso_iff (((pullback x).mapMod A).mapIso e)
  intro i
  rw [← hP i, pulled_mapIso]
  rfl

/-- The stability condition is preserved by isomorphisms carrying the
distinguished steps onto one another. -/
theorem GeometricallyIndexStable.mapIso (h : GeometricallyIndexStable W P) (e : W ≅ Z) :
    GeometricallyIndexStable Z (fun i ↦ Subobject.mapIsoToOrderIso
      (id (α := W.X ≅ Z.X) ((Mod.forget A).mapIso e)) (P i)) :=
  (GeometricallyIndexStable.mapIso_iff (P := P) e (fun _ ↦ rfl)).mp h

end AlgebraicGeometry.Scheme.Modules.Filtration
