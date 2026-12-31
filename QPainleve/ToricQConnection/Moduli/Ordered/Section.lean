/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.FiberedCategory.CoGrothendieck.Section
public import QPainleve.ToricQConnection.Moduli.Ordered.Stable
import QPainleve.ToricQConnection.Moduli.Ordered.Detection
import QPainleve.CategoryTheory.Sites.Descent.EssentialImage
import QPainleve.CategoryTheory.Sites.Descent.Equivalence
import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Precomposition
import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Stack
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

/-! # Descent for ordered and stable modules along a family of configurations -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open Function (FiberOrder occCount)
open TauCeti (IsPrimitive)
open QPainleve.CharacterTorus.Period

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)

variable (roots : Set (Fintype.linearCombination ℤ v).ker) (s : FiberOrder v) (r : I → ℕ)

variable {B : Over (Spec (CommRingCat.of k))} (F : Over B ⥤ ∫ᶜ (configurationStack k o v d roots))
    (hF : F ⋙ baseScheme k o v d roots = Over.forget B ⋙ Over.forget _)

section Family

include hF

local notation "P" => Over.iteratedSliceBackward B ⋙ F
local notation "D" => rayDiagram k o v d roots s (fun _ ↦ Function.FiberOrder.first s)
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))
local notation "A" => integralAlgebra k o v d roots

/-- For any choice of excluded roots and ranks, the ordered groupoids on the
slice of a family of configurations satisfy fpqc descent. Only the comparison
scalars need to be units, so the eigenvalues on a ray may coincide. -/
theorem orderedOver_isStack_of_section :
    (F.op.toPseudofunctor.comp (orderedOver k o v d roots s r)).IsStack
      ((fpqcTopology.over (Spec (CommRingCat.of k))).over B) := by
  rw [Pseudofunctor.isStack_iteratedSlice_iff]
  let e := Pseudofunctor.pullbackCompEquiv (Over.iteratedSliceBackward B).op F.op
    (orderedOver k o v d roots s r)
  refine (Pseudofunctor.isStack_iff_of_isEquivalence e.hom
    (fun U ↦ e.isEquivalence_hom_app ⟨op U⟩)).mp ?_
  change ((P).op.toPseudofunctor.comp ((D).ordered (wt) (rk))).IsStack _
  rw [← OrderedDiagram.ordered_precomp]
  refine OrderedDiagram.ordered_isStack_of_isUnit (B := B.left)
    ((D).precomp (P)) (wt) (rk) ?_ ?_ ?_
  · exact congrArg (fun G ↦ Over.iteratedSliceBackward B ⋙ G) hF
  · intro X Y f _
    exact (Mon.forget _).map_isIso (algebraAtMap A ((P).map f))
  · intro X ρ
    simp only [OrderedDiagram.precomp_eigenvalue]
    exact rayDiagram_exists_isUnit_eigenvalue k o v d roots s _ ((P).obj X) ρ

variable [Fintype (Set.range v)]

local notation "J" => GrothendieckTopology.over (fppfTopology.over (Spec (CommRingCat.of k))) B

/-- Stable modules over any family of configurations satisfy effective fppf
descent. No choice of framing or condition on the root walls is needed. -/
theorem stableOver_isStack_of_section (hv : ∀ i, IsPrimitive (v i)) :
    (F.op.toPseudofunctor.comp (stableOver k o v d roots s r)).IsStack J := by
  have := orderedOver_isStack_of_section k o v d roots s r F hF
  have : (F.op.toPseudofunctor.comp (orderedOver k o v d roots s r)).IsStack J :=
    Pseudofunctor.IsStack.of_le (GrothendieckTopology.over_mono
      (GrothendieckTopology.over_mono fppfTopology_le_fpqcTopology _) _)
  let η := F.op.toPseudofunctor.whiskerLeft ((D).stableToOrdered (wt) (rk))
  refine η.isStack_of_isLocal_essImage J
    (fun U ↦ (D).fullyFaithfulStableToOrdered (wt) (rk) (F.obj U)) ?_
  exact rayDiagram_isLocal_essImageObjectProperty_whiskerLeft_stableToOrdered_of_section
    k o v d roots s r _ hv F hF

end Family

open Pseudofunctor.CoGrothendieck

local notation "Ω" => configurationStack k o v d roots

variable (x : (configurationStack k o v d roots).obj ⟨op B⟩)

/-- Ordered modules over the pullbacks of a single configuration form
an fpqc stack, even when its torsor is nontrivial. -/
theorem orderedOver_pullbackSection_isStack :
    ((pullbackSection Ω x).op.toPseudofunctor.comp (orderedOver k o v d roots s r)).IsStack
      ((fpqcTopology.over (Spec (CommRingCat.of k))).over B) :=
  orderedOver_isStack_of_section k o v d roots s r (pullbackSection Ω x)
    (congrArg (· ⋙ Over.forget _) (pullbackSection_comp_forget Ω x))

variable [Fintype (Set.range v)]

/-- Stable modules over the pullbacks of a single configuration form
an fppf stack. The configuration supplies all comparison isomorphisms. -/
theorem stableOver_pullbackSection_isStack (hv : ∀ i, IsPrimitive (v i)) :
    ((pullbackSection Ω x).op.toPseudofunctor.comp (stableOver k o v d roots s r)).IsStack
      ((fppfTopology.over (Spec (CommRingCat.of k))).over B) :=
  stableOver_isStack_of_section k o v d roots s r (pullbackSection Ω x)
    (congrArg (· ⋙ Over.forget _) (pullbackSection_comp_forget Ω x)) hv

end QPainleve.ToricQConnection.configurationStack
