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

/-! # Splitting the common line on the surjective locus of the framed problem

The full subgroupoid on which the zero diagonal is epic can be tested
on geometric fibres. On this subgroupoid the common line is universal
and can be split off on each test scheme. Extending the splitting to all
stable diagrams requires proving that every geometric stable diagram
belongs to the subgroupoid.
-/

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

local notation "D" => rayDiagram k o v d ∅ s (fun _ ↦ s.first)
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦
  (r) (Subtype.val (s ρ l))

/-- The full subgroupoid of stable diagrams with epic zero diagonal on a
test scheme of the framed base. -/
abbrev framedStableEpiAtZero (U : Over B) :=
  ObjectProperty.FullSubcategory (StableOrdered.epiAtZero (A := (alg U).X)
    ((D).j ((F).obj U)) (wt) ((D).sectionMap ((F).obj U)) ((D).eigenvalue ((F).obj U)) (rk))

local notation "E" => framedStableEpiAtZero k o v d s

private theorem framedStable_zeroSteps_map {U V : Over B} (f : U ⟶ V) (M : (P).obj (O V)) :
    (fun i ↦ filtration (A := (alg U).X)
      (((P).map f.op.toLoc).toFunctor.obj M).obj i 0) =
      fun i ↦ pulled f.left.left (filtration (A := (alg V).X) M.obj i 0) := by
  funext i
  exact (filtration_def _ i 0).trans
    ((framedStable_map_step k o v d s f M (.inl (i, 0))).trans
      (congrArg (pulled f.left.left) (filtration_def (A := (alg V).X) M.obj i 0).symm))

/-- The zero diagonal remains epic under arbitrary change of test scheme. -/
theorem framedStable_epiAtZero_map {U V : Over B} (f : U ⟶ V) (M : (P).obj (O V))
    (h : Epi (Subobject.quotientDiagonal (fun i ↦ filtration (A := (alg V).X) M.obj i 0))) :
    Epi (Subobject.quotientDiagonal (fun i ↦
      filtration (A := (alg U).X) (((P).map f.op.toLoc).toFunctor.obj M).obj i 0)) := by
  exact (congrArg (fun Z ↦ Epi (Subobject.quotientDiagonal Z))
    (framedStable_zeroSteps_map k o v d s f M)).mpr
    (epi_quotientDiagonal_pulled (fun i ↦ filtration (A := (alg V).X) M.obj i 0) f.left.left)

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)

include hv in
/-- Membership in the surjective locus can be tested on the geometric
pullbacks of the given diagram. -/
theorem framedStable_epiAtZero_iff_forall_geometric (U : Over B) (M : (P).obj (O U)) :
    Epi (Subobject.quotientDiagonal (fun i ↦ filtration (A := (alg U).X) M.obj i 0)) ↔
      ∀ {K : Type} [Field K] [IsAlgClosed K]
      (x : Spec (.of K) ⟶ (B).left) (f : pt x ⟶ U),
      Epi (Subobject.quotientDiagonal (fun i ↦
        filtration (A := (alg (pt x)).X) (((P).map f.op.toLoc).toFunctor.obj M).obj i 0)) := by
  refine ⟨fun h _ _ _ _ f ↦ framedStable_epiAtZero_map k o v d s f M h, ?_⟩
  intro hg
  refine (M.property.index.epi_iff_forall_geometric M.property.toIsOrdered.steps.antitone
    (fun ρ ↦ rayDiagram_grade_rank k o v d ∅ s (r) (fun _ ↦ s.first)
      ((F).obj U) (StableOrdered.forget.obj M) ρ (hv ρ)) 0).mpr ?_
  intro K _ _
  change ∀ x : Spec (.of K) ⟶ U.left.left, _
  intro x
  let y := x ≫ U.hom.left
  let f : pt y ⟶ U := Over.homMk (Over.homMk x (by
    change x ≫ U.left.hom = (x ≫ U.hom.left) ≫ (B).hom
    rw [Category.assoc, Over.w])) (by ext; rfl)
  exact (congrArg (fun Z ↦ Epi (Subobject.quotientDiagonal Z))
    (framedStable_zeroSteps_map k o v d s f M)).mp (hg y f)

include hv in
/-- The zero intersection on the surjective locus is a line commuting
with arbitrary base change. -/
theorem framedStableEpiAtZero_window (U : Over B) (M : E U) :
    Window 1 (fun i ↦ filtration (A := (alg U).X) M.obj i 0) := by
  obtain ⟨hs, he⟩ := StableOrdered.epiAtZero_iff.mp M.property
  let Z : (P).obj (O U) := ⟨M.obj, hs⟩
  have hw := Z.property.index.window_of_epi Z.property.toIsOrdered.steps.antitone
    (fun ρ ↦ rayDiagram_grade_rank k o v d ∅ s (r) (fun _ ↦ s.first)
      ((F).obj U) (StableOrdered.forget.obj Z) ρ (hv ρ))
    Z.property.toIsOrdered.steps.iSup_eq_top 0 he
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hw
  exact hw

include hv in
/-- The common zero step of a diagram on the surjective locus is invertible. -/
theorem framedStableEpiAtZero_isInvertible (U : Over B) (M : E U) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _
      (Subobject.underlying.obj (⨅ i, filtration (A := (alg U).X) M.obj i 0)) :=
  (congrFun isVectorBundleOfRank_one _).mp
    (Window.fixedRank (framedStableEpiAtZero_window k o v d s hv U M) (by decide))

/-- Over each test scheme, stable diagrams with epic zero diagonal are
equivalent to such diagrams framed on the common line times arbitrary lines. -/
abbrev framedStableEpiAtZeroFrameEquivalence (U : Over B) :
    StableOrdered.WithFrame (A := (alg U).X) (framedStableEpiAtZero_isInvertible k o v d s hv U) ×
      Core (TauCeti.AlgebraicGeometry.InvertibleSheaf U.left.left) ≌ E U :=
  StableOrdered.frameEquivalence (A := (alg U).X)
    (framedStableEpiAtZero_isInvertible k o v d s hv U)

end QPainleve.ToricQConnection.configurationStack
