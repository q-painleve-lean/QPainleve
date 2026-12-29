/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.EpiAtZero.Image
public import QPainleve.ToricQConnection.Moduli.Ordered.Stable
public import QPainleve.ToricQConnection.Moduli.Ordered.Grade
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Line

/-! # The stable diagrams with surjective zero diagonal over all configurations -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti (IsPrimitive)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) (r : I → ℕ) [Fintype (Set.range v)]

open Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

local notation "Ω" => configurationStack k o v d roots
local notation "D" => rayDiagram k o v d roots s (fun _ ↦ s.first)
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))
local notation "P" => OrderedDiagram.stableEpiAtZeroProperty (D) (wt) (rk)
local notation "Alg" => integralAlgebra k o v d roots

/-- Stable ordered modules with epic zero diagonal, over the whole configuration category. -/
abbrev stableEpiAtZeroOver := (P).fullsubcategory

/-- Allowing different references on each configuration gives the same
subfamily, including its pullbacks and coherence isomorphisms. -/
theorem stableEpiAtZero_eq_stableEpiAtZeroOver
    (a : (∫ᶜ Ω) → ∀ ρ : Set.range v, {i // v i = ρ.val}) :
    ((rayDiagram k o v d roots s a).stableEpiAtZeroProperty (wt) (rk)).fullsubcategory =
      stableEpiAtZeroOver k o v d roots s r := by
  unfold stableEpiAtZeroOver
  congr 1
  exact OrderedDiagram.stableEpiAtZeroProperty_eq_of_property_eq _ _ _ _
    (rayDiagram_property_eq k o v d roots s r a)

/-- The full inclusion retaining the stable ordered diagram. -/
abbrev stableEpiAtZeroInclusion :
    stableEpiAtZeroOver k o v d roots s r ⟶ stableOver k o v d roots s r :=
  (D).stableEpiAtZeroToStable (wt) (rk)

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)

include hv in
/-- The intersection at zero is a universal line, including on nontrivial configuration
torsors. Only primitivity and the index and rank conditions enter the computation. -/
theorem stableEpiAtZeroOver_window (X : ∫ᶜ Ω)
    (M : (labelledPropertyAt (P) X).FullSubcategory) :
    Window 1 (fun i ↦ filtration (A := (algebraAt (Alg) X).X) M.obj i 0) := by
  obtain ⟨hs, he⟩ := StableOrdered.epiAtZero_iff.mp
    (((D).stableEpiAtZeroProperty_iff (wt) (rk) X M.obj).mp M.property)
  let Z : (stableOver k o v d roots s r).obj ⟨op X⟩ := ⟨M.obj, hs⟩
  have hw := Z.property.index.window_of_epi Z.property.toIsOrdered.steps.antitone
    (fun ρ ↦ rayDiagram_grade_rank k o v d roots s r (fun _ ↦ s.first)
      X (StableOrdered.forget.obj Z) ρ (hv ρ))
    Z.property.toIsOrdered.steps.iSup_eq_top 0 he
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hw
  exact hw

end QPainleve.ToricQConnection.configurationStack
