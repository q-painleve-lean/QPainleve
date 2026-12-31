/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.EpiAtZero
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

/-! # The open of simultaneous lifting on framed test schemes -/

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

local notation "D" => rayDiagram k o v d ∅ s (fun _ ↦ s.first)
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦
  (r) (Subtype.val (s ρ l))

open Bicategory
open scoped Pseudofunctor.StrongTrans

local notation "η" => framedStableEpiAtZeroInclusion k o v d s

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)

/-- The open where every tuple of principal parts at zero lifts simultaneously.
The defining obstruction is finitely presented even for a non-quasi-compact test. -/
def framedStableEpiAtZeroOpen {U : Over B} (M : (P).obj (O U)) : U.left.left.Opens := by
  let W₀ := M.property.index.epiLocus M.property.toIsOrdered.steps.antitone
    (fun ρ ↦ rayDiagram_grade_rank k o v d ∅ s (r) (fun _ ↦ s.first)
      ((F).obj U) (StableOrdered.forget.obj M) ρ (hv ρ)) 0
  exact W₀

local notation "W" => framedStableEpiAtZeroOpen k o v d s hv

/-- A pullback lifts through the fully faithful inclusion exactly when its
structure map lands in the open. -/
theorem mem_framedStableEpiAtZero_localImageSieve_iff {U V : Over B}
    (M : (P).obj (O U)) (f : V ⟶ U) :
    (η).localImageSieve M f ↔ Set.range f.left.left ⊆ W M := by
  rw [Pseudofunctor.StrongTrans.mem_localImageSieve_iff]
  refine (framedStableEpiAtZeroInclusion_essImage_iff k o v d s V
    (((P).map f.op.toLoc).toFunctor.obj M)).trans ?_
  refine Iff.trans ?_ (M.property.index.epi_pulled_iff M.property.toIsOrdered.steps.antitone
    (fun ρ ↦ rayDiagram_grade_rank k o v d ∅ s (r) (fun _ ↦ s.first)
      ((F).obj U) (StableOrdered.forget.obj M) ρ (hv ρ)) 0 f.left.left)
  exact iff_of_eq (congrArg (fun Z ↦ Epi (Subobject.quotientDiagonal Z))
    (funext fun i ↦ (D).reindex_filtration (wt) (rk) ((F).map f)
      (StableOrdered.forget.obj M) i 0))

end QPainleve.ToricQConnection.configurationStack
