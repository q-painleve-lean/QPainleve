/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.Basic
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.EssentialImage

/-! # The stable inclusion over the full framed parameter scheme -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)
    (s : FiberOrder v) [Fintype (Set.range v)]

open QPainleve.CharacterTorus.Period Bicategory
open scoped Pseudofunctor.StrongTrans

local notation "B" => centerScheme k v d ∅
local notation "F" => chartFunctor k o v d ∅
local notation "D" => rayDiagram k o v d ∅ s (fun _ ↦ Function.FiberOrder.first s)
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val
local notation "r" => fun i ↦ Int.toNat (d.val i)
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

/-- Ordered groupoids on the full framed base before imposing the two
index conditions, with every occurrence given its prescribed rank. -/
abbrev framedOrdered : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1} :=
  (F).op.toPseudofunctor.comp (orderedOver k o v d ∅ s (r))

/-- The full inclusion of stable objects over the framed parameter scheme. -/
abbrev framedStableToOrdered : framedStable k o v d s ⟶ framedOrdered k o v d s :=
  (F).op.toPseudofunctor.whiskerLeft ((D).stableToOrdered (wt) (rk))

local notation "η" => framedStableToOrdered k o v d s

/-- Stability does not restrict isomorphisms between stable families. -/
def fullyFaithfulFramedStableToOrdered (U : Over B) :
    ((η).app ⟨op U⟩).toFunctor.FullyFaithful :=
  (D).fullyFaithfulStableToOrdered (wt) (rk) ((F).obj U)

instance framedOrdered_isGroupoid (U : LocallyDiscrete (Over B)ᵒᵖ) :
    IsGroupoid ((framedOrdered k o v d s).obj U) :=
  inferInstanceAs (IsGroupoid ((orderedOver k o v d ∅ s (r)).obj ⟨op ((F).obj U.as.unop)⟩))

end QPainleve.ToricQConnection.configurationStack
