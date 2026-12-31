/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Framed.CommonLine
import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Equivalence

/-!
# Detecting the surjective subfamily on geometric points

The inclusion is fully faithful on every test scheme. A stable family belongs to
its essential image exactly when simultaneous lifting holds at every geometric
point. Consequently this fibre test suffices to promote the inclusion to a
relative equivalence.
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

open Bicategory
open scoped Pseudofunctor.StrongTrans

local notation "η" => framedStableEpiAtZeroInclusion k o v d s
local notation "Z" => framedStableEpiAtZeroFamily k o v d s

/-- The extra lifting condition leaves all isomorphisms unchanged. -/
def fullyFaithfulFramedStableEpiAtZeroInclusion (U : Over B) :
    ((η).app (O U)).toFunctor.FullyFaithful :=
  (D).fullyFaithfulStableEpiAtZeroToStable (wt) (rk) ((F).obj U)

instance framedStableEpiAtZeroInclusion_app_full (i : LocallyDiscrete (Over B)ᵒᵖ) :
    ((η).app i).toFunctor.Full :=
  (fullyFaithfulFramedStableEpiAtZeroInclusion k o v d s i.as.unop).full

instance framedStableEpiAtZeroInclusion_app_faithful (i : LocallyDiscrete (Over B)ᵒᵖ) :
    ((η).app i).toFunctor.Faithful :=
  (fullyFaithfulFramedStableEpiAtZeroInclusion k o v d s i.as.unop).faithful

/-- A family is in the image precisely when its zero diagonal is epic. -/
theorem framedStableEpiAtZeroInclusion_essImage_iff (U : Over B) (M : (P).obj (O U)) :
    ((η).app (O U)).toFunctor.essImage M ↔
      Epi (Subobject.quotientDiagonal (fun i ↦ filtration (A := (alg U).X) M.obj i 0)) := by
  have h := (D).stableEpiAtZeroToStable_essImage_iff (wt) (rk) ((F).obj U) M
  rw [Pseudofunctor.StrongTrans.essImageObjectProperty_prop] at h
  exact h

variable (hv : ∀ ρ : Set.range v, IsPrimitive ρ.val)

include hv in
/-- It suffices to test membership in the essential image after all geometric
pullbacks. -/
theorem framedStableEpiAtZeroInclusion_essImage_iff_forall_geometric
    (U : Over B) (M : (P).obj (O U)) :
    ((η).app (O U)).toFunctor.essImage M ↔
      ∀ {K : Type} [Field K] [IsAlgClosed K]
        (x : Spec (.of K) ⟶ (B).left) (f : pt x ⟶ U),
        ((η).app (O (pt x))).toFunctor.essImage (((P).map f.op.toLoc).toFunctor.obj M) := by
  simp only [framedStableEpiAtZeroInclusion_essImage_iff]
  exact framedStable_epiAtZero_iff_forall_geometric k o v d s hv U M

include hv in
/-- The inclusion is an equivalence of families exactly when the zero diagonal
is epic for all stable objects over algebraically closed fields. -/
theorem framedStableEpiAtZeroInclusion_equivalence_iff :
    (∃ e : Bicategory.Equivalence (Z) (P), e.hom = (η)) ↔
      ∀ {K : Type} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ (B).left)
        (M : (P).obj (O (pt x))),
        Epi (Subobject.quotientDiagonal (fun i ↦
          filtration (A := (alg (pt x)).X) M.obj i 0)) := by
  rw [(η).exists_equivalence_iff_forall_essSurj]
  constructor
  · intro h K _ _ x M
    exact (framedStableEpiAtZeroInclusion_essImage_iff k o v d s _ M).mp
      ((h (O (pt x))).mem_essImage M)
  · intro hg
    rintro ⟨⟨U⟩⟩
    refine ⟨fun M ↦ ?_⟩
    apply (framedStableEpiAtZeroInclusion_essImage_iff_forall_geometric k o v d s hv U M).mpr
    exact fun x _ ↦ (framedStableEpiAtZeroInclusion_essImage_iff k o v d s _ _).mpr (hg x _)

end QPainleve.ToricQConnection.configurationStack
