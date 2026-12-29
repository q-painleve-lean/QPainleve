/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Frame
public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.Basic
public import QPainleve.ToricQConnection.Moduli.Ordered.Grade
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Line

/-! # The common line in the stable groupoid on the framed base -/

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
local notation "r" => fun i ↦ Int.toNat (d.val i)
local notation "O" U:arg => LocallyDiscrete.mk (op U)
local notation "pt" x:arg => CategoryTheory.Functor.obj
  (Over.iteratedSliceBackward B) (Over.mk x)
local notation "alg" U:arg => algebraAt (integralAlgebra k o v d ∅)
  (CategoryTheory.Functor.obj (F) U)

/-- Surjectivity of the zero diagonal on the stable objects over all
algebraically closed field points of the framed base. -/
def GeometricallyEpiAtZero : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ (B).left)
    (M : (P).obj (O (pt x))), Epi (Subobject.quotientDiagonal (fun i ↦
      filtration (A := (alg (pt x)).X) M.obj i 0))

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)
    (hg : GeometricallyEpiAtZero k o v d s)

include hv hg in
/-- Surjectivity on geometric points gives the universal line at zero
on every test scheme of the framed problem. -/
theorem framedStable_window (U : Over B) (M : (P).obj (O U)) :
    Window 1 (fun i ↦ filtration (A := (alg U).X) M.obj i 0) := by
  refine (M.property.index.line_of_geometric_epi M.property.toIsOrdered.steps.antitone
    (fun ρ ↦ rayDiagram_grade_rank k o v d ∅ s (r) (fun _ ↦ s.first)
      ((F).obj U) (StableOrdered.forget.obj M) ρ (hv ρ))
    M.property.toIsOrdered.steps.iSup_eq_top ?_).1
  intro K _ _
  change ∀ x : Spec (.of K) ⟶ U.left.left, _
  intro x
  let y := x ≫ U.hom.left
  let f : pt y ⟶ U := Over.homMk (Over.homMk x (by
    change x ≫ U.left.hom = (x ≫ U.hom.left) ≫ (B).hom
    rw [Category.assoc, Over.w])) (by ext; rfl)
  have he := hg y (((P).map f.op.toLoc).toFunctor.obj M)
  have e : (fun i ↦ filtration (A := (alg (pt y)).X)
      (((P).map f.op.toLoc).toFunctor.obj M).obj i 0) =
      fun i ↦ pulled x (filtration (A := (alg U).X) M.obj i 0) := by
    funext i
    exact (filtration_def _ i 0).trans
      ((framedStable_map_step k o v d s f M (.inl (i, 0))).trans
        (congrArg (pulled x) (filtration_def (A := (alg U).X) M.obj i 0).symm))
  exact (congrArg (fun Z ↦ Epi (Subobject.quotientDiagonal Z)) e).mp he

local notation "line" U:arg => fun M ↦ Eq.mp (congrFun isVectorBundleOfRank_one _)
  (Window.fixedRank (framedStable_window k o v d s hv hg U M) (by decide))

/-- On each test scheme the stable groupoid factors as diagrams with a
chosen frame of the common line times arbitrary lines. The geometric
surjectivity test is the only input beyond primitivity. -/
abbrev framedStableFrameEquivalence (U : Over B) :
    StableOrdered.WithFrame (A := (alg U).X) (line U) ×
      Core (TauCeti.AlgebraicGeometry.InvertibleSheaf U.left.left) ≌ (P).obj (O U) :=
  StableOrdered.frameEquivalence (A := (alg U).X) (line U)

end QPainleve.ToricQConnection.configurationStack
