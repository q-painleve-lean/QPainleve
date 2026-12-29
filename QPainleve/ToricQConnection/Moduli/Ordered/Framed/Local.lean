/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.LinearCombination.FiberOrder
public import QPainleve.ToricQConnection.Moduli.Ordered.Detection
public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.Inclusion
public import QPainleve.CategoryTheory.Sites.Descent.EssentialImage

/-! # Fppf locality of the stable locus over the framed base

The ordered ambient groupoids retain all steps and all actions. On that
ambient problem, membership in the stable locus is local, with no root
exclusion and for arbitrary test schemes. Consequently, descent for the
ordered problem suffices for descent of the stable one.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti (IsPrimitive)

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
local notation "J" => GrothendieckTopology.over (fppfTopology.over (Spec (CommRingCat.of k))) B

local notation "η" => framedStableToOrdered k o v d s
local notation "P" => framedOrdered k o v d s

/-- Inside the ordered groupoid, only the two index conditions remain. -/
@[simp↓] theorem framedStableToOrdered_essImage_iff (U : Over B)
    (M : (D).Fibre (wt) (rk) ((F).obj U)) :
    (η).essImageObjectProperty.prop ⟨op U⟩ M ↔
      HasLocalDiagonalIndex (filtration M.obj) (s.multiplicity (r)) 1 ∧
        GeometricallyIndexStable M.obj.W (fun ρ ↦ filtration M.obj ρ 0) := by
  have h := (D).stableToOrdered_essImage_iff (wt) (rk) ((F).obj U) M
  rw [Pseudofunctor.StrongTrans.essImageObjectProperty_prop] at h ⊢
  refine h.trans ?_
  have hm : s.multiplicity (r) = (fun ρ ↦ ∑ l, r (s ρ l).val) := funext (s.multiplicity_def (r))
  rw [hm]
  exact ⟨fun h ↦ ⟨h.index, h.stable⟩, fun h ↦ ⟨M.property, h.1, h.2⟩⟩

/-- Stability is fppf local on the full framed parameter scheme, including
the root walls. This does not require the ambient problem to be a stack. -/
theorem isLocal_essImageObjectProperty_framedStableToOrdered (hv : ∀ i, IsPrimitive (v i)) :
    (η).essImageObjectProperty.IsLocal J := by
  rw [fppfTopology, over_toGrothendieck_eq_toGrothendieck_comap_forget,
    over_toGrothendieck_eq_toGrothendieck_comap_forget]
  refine rayDiagram_isLocal_essImageObjectProperty_whiskerLeft_stableToOrdered
    k o v d ∅ s (r) (fun _ ↦ s.first) hv F _ ?_
  rw [← Precoverage.comap_comp]
  exact le_of_eq (by rfl)

/-- Descent for the framed stable groupoids reduces to descent before
the two index conditions are imposed. -/
theorem framedStable_isStack_of_ordered (hv : ∀ i, IsPrimitive (v i)) [(P).IsStack J] :
    (framedStable k o v d s).IsStack J :=
  (η).isStack_of_isLocal_essImage J
    (fun U ↦ (D).fullyFaithfulStableToOrdered (wt) (rk) ((F).obj U))
    (isLocal_essImageObjectProperty_framedStableToOrdered k o v d s hv)

end QPainleve.ToricQConnection.configurationStack
