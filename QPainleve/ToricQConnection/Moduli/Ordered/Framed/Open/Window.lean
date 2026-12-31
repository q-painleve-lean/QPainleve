/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.Open
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Window.Basic

/-! # The largest open with a universal intersection line -/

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
local notation "alg" U:arg => algebraAt (integralAlgebra k o v d ∅)
  (CategoryTheory.Functor.obj (F) U)

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)

local notation "W" => framedStableEpiAtZeroOpen k o v d s hv
local notation "η" => framedStableEpiAtZeroInclusion k o v d s

/-- On any framed test, the zero intersection is a universal line exactly
when the test lands in the surjective open. The intersection is formed
after reindexing all the labelled steps. -/
theorem framedStable_window_map_iff {U V : Over B} (f : V ⟶ U) (M : (P).obj (O U)) :
    Window 1 (fun i ↦ filtration (A := (alg V).X)
      (((P).map f.op.toLoc).toFunctor.obj M).obj i 0) ↔
      Set.range f.left.left ⊆ W M := by
  let L := ((P).map f.op.toLoc).toFunctor.obj M
  refine Iff.trans ?_ (mem_framedStableEpiAtZero_localImageSieve_iff k o v d s hv M f)
  rw [(η).mem_localImageSieve_iff]
  refine Iff.trans ?_ (framedStableEpiAtZeroInclusion_essImage_iff k o v d s V L).symm
  have hw := L.property.index.window_iff_epi L.property.toIsOrdered.steps.antitone
    (fun ρ ↦ rayDiagram_grade_rank k o v d ∅ s (r) (fun _ ↦ s.first)
      ((F).obj V) (StableOrdered.forget.obj L) ρ (hv ρ))
    L.property.toIsOrdered.steps.iSup_eq_top 0 (by simp)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hw
  exact hw

end QPainleve.ToricQConnection.configurationStack
